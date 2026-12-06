#!/bin/sh
# Check everything in this repository. Needs Lean 4.15.0 on PATH (see lean-toolchain) and python3.
set -eu
cd "$(dirname "$0")"
fail() { echo "FAIL: $*" >&2; exit 1; }

echo "== 1. Lean version"
lean --version | grep -q 'version 4\.15\.0' || fail "need Lean 4.15.0, found: $(lean --version)"
lean --version

echo "== 2. SHA-256 checksums"
if command -v sha256sum >/dev/null 2>&1; then (cd lean && sha256sum -c SHA256SUMS) || fail "checksum mismatch"
else (cd lean && shasum -a 256 -c SHA256SUMS) || fail "checksum mismatch"; fi

echo "== 3. Forbidden tokens outside comments"
for f in lean/ChallengeDefs.lean lean/Solution.lean lean/ResilientPhase.lean lean/SARCore.lean lean/Certificates.lean; do
  hits=$(python3 tools/strip_comments.py "$f" | grep -n -E \
    '(^|[^A-Za-z0-9_.])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|set_option|opaque)([^A-Za-z0-9_]|$)' || true)
  [ -z "$hits" ] || { echo "$hits"; fail "forbidden token in $f"; }
  echo "$f: clean"
done

echo "== 4. Compile (SARCore takes about 3 minutes)"
build=$(mktemp -d "${TMPDIR:-/tmp}/rpp.XXXXXX")
trap 'rm -rf "$build"' EXIT
for m in ChallengeDefs Challenge SARCore ResilientPhase Solution Certificates; do
  start=$(date +%s)
  LEAN_PATH="$build" lean -o "$build/$m.olean" "lean/$m.lean" > "$build/$m.log" 2>&1 \
    || { cat "$build/$m.log"; fail "$m did not compile"; }
  if [ "$m" != Challenge ] && grep -q -E 'error|declaration uses .sorry.' "$build/$m.log"; then
    cat "$build/$m.log"; fail "$m reported errors"; fi
  echo "$m: compiled in $(( $(date +%s) - start )) s"
done

echo "== 5. Comparator: Solution proves exactly the statements in Challenge"
LEAN_PATH="$build" lean/check_comparator.sh > "$build/cmp.out" 2>&1 || { cat "$build/cmp.out"; fail "comparator check failed"; }
cat "$build/cmp.out"

echo "== 6. Axioms of the 49 Table 1 certificates (expected: none)"
{ echo "import Certificates"
  grep -o '^theorem [A-Za-z0-9_]*' lean/Certificates.lean | sed 's/^theorem /#print axioms ResilientCertificates./'
} > "$build/Check.lean"
LEAN_PATH="$build" lean "$build/Check.lean" > "$build/check.out" 2>&1 || { cat "$build/check.out"; fail "axiom check failed"; }
n=$(grep -c "does not depend on any axioms" "$build/check.out")
[ "$n" -eq 49 ] || { cat "$build/check.out"; fail "expected 49 axiom-free certificates, got $n"; }
echo "PASS: all 49 certificates use no axioms."

echo "== 7. Table 1 scan, the n = 11 construction, and the certificate generator"
python3 -I analysis/scan_table.py | tail -1
python3 -I analysis/mm_construction.py | tail -1
python3 -I analysis/kt_mu_r_check.py | tail -1
cp lean/Certificates.lean "$build/Certificates.lean.orig"
python3 -I tools/gen_certificates.py
cmp -s lean/Certificates.lean "$build/Certificates.lean.orig" || fail "lean/Certificates.lean differs from tools/gen_certificates.py output"
echo "PASS: lean/Certificates.lean matches the generator."

echo "== ALL CHECKS PASSED"
