# Reproducing the paper and Lean results

Start with the [paper](../paper/main.pdf) for the mathematical statements and the
[project README](../README.md) for the mapping between the paper and Lean declarations.

## Clone with GitHub CLI

Use a GitHub account with access to the repository. Run `gh auth login` if
`gh auth status` shows that you need to sign in.

```sh
gh auth status
gh repo clone LizzoLizard/resilient-pure-phase
cd resilient-pure-phase
```

## Build and verify the Lean results

Use Elan to select the Lean version pinned in [`lean-toolchain`](../lean-toolchain).
Run these commands from the repository root. The verification script also needs Python 3.

```sh
lean --version
lake build
./verify.sh
```

The [verification script](../verify.sh) checks the Lean version and source checksums,
compiles the modules, compares the challenge and solution statements, checks the
axioms of the Table 1 certificates, and runs the arithmetic scripts. The full
verification ends with `ALL CHECKS PASSED`.

## Reproduce the arithmetic checks

These commands run independently of Lean:

```sh
python3 -I analysis/scan_table.py
python3 -I analysis/mm_construction.py
python3 -I analysis/kt_mu_r_check.py
```

- The table scan recomputes the 49 reported improvements and prints `TABLE VERIFIED`.
- The Maiorana–McFarland construction checks a 2-resilient function on 11 variables with nonlinearity 992.
- The Kasami–Tokura check enumerates the small cases for the `μ = r` calculation in Theorem 4.1 and Remark 4.1.

## Rebuild the paper

With Tectonic installed, compile from the `paper/` directory so the build can find
[`table1.tex`](../paper/table1.tex).

```sh
cd paper
tectonic -X compile main.tex
```

The build writes [`paper/main.pdf`](../paper/main.pdf). Run
`python3 tools/gen_table_tex.py` from the repository root to regenerate the table
before compiling if the scan inputs change.
