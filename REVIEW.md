# Review and status

## Status after v0.2.0 (2026-12-05)

Status of each item of the original review (below). Theorem numbers refer to the rewritten paper.

| Item | Status |
|---|---|
| A1 title, coined names | Done. Plain names only ("residue phase", "quadratic lemma"). |
| A2 abstract | Rewritten in plain sentences; no "strictly", "doubling" or "without computer search". |
| A3 classical inputs | Theorem 2.1 states RM minimum weight, the 3/2 gap and Kasami–Tokura (as in Gopalan–Klivans–Zuckerman, Thm 9) with hypotheses. Dickson is no longer used. |
| A4 baseline | Definition 2.1 (classical peak bound, Sarkar–Maitra plus Carlet (57)). |
| A5 notation | One notation table; one phase symbol `Q_k`. |
| A6 asymptotics | Moved to Remark 4.3. Theorems state exact inequalities. |
| A7 tone | Done. |
| A8 computation | Proposition 6.1 (Computational) with method and checks. Lean names only in Section 7 and Appendix A. |
| A9 related work | Section 1.5. |
| A10 authorship | Author: Daniel Ayomide Shittu, Rowan University. Neon and Claude are in the Acknowledgements and `formalization.yaml`. |
| B1 KT transcription | Checked against GKZ08 Thm 9 (r ≥ 2, wt < 2^{n−r+1}). **Correction (after v0.2.0 review by another agent):** the v0.2.0 proof of the case μ = r computed the "degree-one part" of a product of affine forms ignoring that a_i^2 = a_i, and the claim is false for t = 1 (counterexample in Remark 4.1, brute-force check in `analysis/kt_mu_r_check.py`). Theorem 4.1 now proves the full bound for t ≥ 2 (using the zeros at e_i + e_j) and 2^{n−k+2} − 2^{n−2k+3} for t = 1. Only Case A of Theorem 4.4 with t = 1 uses this; it now counts 7/8 · M_0 points. All 49 table rows still hold (`analysis/scan_table.py`, `lean/Certificates.lean`); for n = 11, t = 1, E_A = 4,132,864 < 4^11. |
| B2 992 exact | Example 4.1: Maiorana–McFarland, verified by `analysis/mm_construction.py`. |
| B3 novelty | No prior improvement found. For n = 9 the bound 240 also follows from ρ(1,9) = 242 (Hou–Sabo–Slaughter 2026; Li 2026), see Remark 3.2. Best known: 16264 (n = 15, Sarkar–Maitra ePrint 2007/427). Carlet's degree refinement means the new content is about functions of maximal degree. |
| B4 CI at a = 0 | Lemma 2.4(b) proved in full. |
| B5 Case C | Remark 4.2. The 3/2 gap is stated as Theorem 2.1(b). |
| B6 Table completeness | `analysis/scan_table.py` performs the scan. It finds 49 rows; the old table missed n = 9. |
| B7 own repos | GOP and DPR cited; Section 1.5 says how this paper differs. |
| C1 reuse core | `lean/SARCore.lean` copied unchanged from directional-phase-rigidity. |
| C2 remove Dickson axiom | Done. Lemma 3.2 is proved elementarily (pairing plus plateau). No custom axioms. |
| C3 end-to-end + comparator | Nine statements in `Challenge.lean`, proved in `Solution.lean`, checked by `check_comparator.sh` and `verify.sh`. |
| C4 certificates | All 49 rows, including n = 59 and 97, in `lean/Certificates.lean`. |
| LICENSE, CITATION, CI | Added (MIT code, CC BY 4.0 paper; `.github/workflows/lean.yml`). |
| Zenodo, make public | **Not done.** Left to the author. |

---

## Original review (v0.1.1)

Review date: 2026-12-05. Source reviewed: `~/Downloads/resilient_pure_phase_lean` (paper `main.tex`,
220 lines; `ResilientPureQuad.lean`, 466 lines; `formalization.yaml`).

The yardstick is Carlet's response to the nl242 Zenodo v4, as recorded in
`~/nl242-github/nl242/nl242_release_v1/paper/REWRITE_NOTES_v5.md`. In short: write a conventional,
readable mathematics paper, with the Lean as supporting evidence and not the frame. That means:
self-contained statements, definitions before use, no notation clashes, every computational step
labelled, a plain tone, and proofs that a referee can follow.

## Verdict

**Not yet readable by that standard, but the mathematics looks short and mostly sound.** The core
idea fits in one sentence. Divisibility makes the residue phase `Q = (W_f/2^k) mod 2` a low-degree
polynomial that vanishes on the Hamming ball. So `1 + Q` is a Reed–Muller codeword whose support
contains `{0, e_1, …, e_n}`, and that kills the low-weight codewords. The paper hides this idea
under a dense abstract and coined names, and it leans on two classical theorems that it never states.

The companion files were in a worse state than the paper (now fixed in this repo; see the end).

## What I checked

* **Every energy inequality in Table 1 and the corollaries holds in exact integer arithmetic.** The
  residue condition on P holds in every row, and in every row P is exactly the Sarkar–Maitra /
  Parseval floor. The check is `analysis/check_certificates.py`.
* The proofs of Lemma 1, Theorem 3 (3/8), Theorem 5 (Kasami–Tokura doubling), Theorem 7 (rank split)
  and Theorem 9 (CI) are correct in outline. I re-derived the numbers in Corollaries 4, 6, 8 and 10
  by hand.
* **Not checked:** the transcription of the Kasami–Tokura classification, the novelty of the bounds,
  or the existence of 2-resilient (11, nl 992) functions. See items B1–B3.

## A. Presentation (Carlet's points)

1. **Title and coined names.** The old title ("Ball-Vanishing Phase Rigidity and Universal Rank-Split
   Hyperplane Descent") was jargon. The new title is plain and is now in `main.tex`. Do the same
   inside the paper:
   * replace "Master ball-vanishing 2× rigidity" with "Theorem (weight of the residue phase)";
   * drop "universal" and "1.5×";
   * rename "Ball-vanishing phase degree" as "Lemma (residue phase)".
2. **Abstract.** The abstract is one 170-word paragraph with four results, eleven numbers and the
   undefined δ. Rewrite it in about 6 plain sentences:
   * the problem (upper bounds on nonlinearity of t-resilient functions, odd n);
   * the one idea;
   * the two headline results (`nl_{1-res}(15) ≤ 16288`, `nl_{2-res}(11) = 992`), each with
     "improving Sarkar–Maitra by 4/8";
   * one sentence on the general theorems.

   Remove "strictly new", "doubling" and "without computer search".
3. **State the classical inputs as numbered results with exact hypotheses.** Add a Preliminaries
   section with:
   * (a) Dickson's theorem: the weight distribution of a quadratic of rank 2h;
   * (b) the minimum-weight codewords of RM(r,n) are exactly the products of r independent affine forms;
   * (c) the Kasami–Tokura theorem for weights < 2·2^{n−r}, quoted with its conditions on r and n;
   * (d) the gap from 2^{n−r} to (3/2)·2^{n−r} (used silently in Theorems 7 and 9);
   * (e) the Sarkar–Maitra/Tarannikov divisibility, and the CI weight divisibility `2^t | wt(f)`.

   Then the proofs can say "by Theorem 2.3(c)" instead of re-describing classifications inline.
4. **State the baseline once.** Write the Sarkar–Maitra bound as a formula: max|W| ≥ the least
   multiple of 2^{t+2} that is ≥ 2^{n/2}. Table 1's "Sarkar–Maitra − 8" is meaningless without it.
   Define nl_{t-res}(n) and nl_{t-CI}(n).
5. **Notation clashes and overload.** Fix these:
   * `r` is both the half-rank in Dickson (Thm 3) and the RM order `k−1` (Thm 5);
   * the phase has five names: `Q^{(k)}`, `Q_t`, `Q^{CI}_t`, `Q_L` and `Q_1`/`Q_2` (README). Use one
     `Q_k := (W_f/2^k) mod 2`, plus a restriction notation;
   * `M`, `M_0` and `M_4` are all "number of points with extra divisibility";
   * `Z_{n,t}` and `Z^{CI}_{n,t}`;
   * `P` (the assumed peak bound) is never introduced as such.

   Put one notation table in §1.
6. **Separate exact statements from asymptotics.** "Window δ < 4", "δ < 3" and the "+O(1)" expansion
   appear inside theorem statements and proofs. Move them to a remark after each theorem, with the
   exact inequality kept in the theorem.
7. **Tone.** Remove "strictly", "exact maximum" (unless B2 is settled), "even without balancedness"
   and "(unbalanced!)". Remove exclamation marks from the Lean docstrings.
8. **Label computation.** The table rows are exact integer checks. Say once:
   "Proposition (Computational): the inequalities in Table 1 hold; checked in exact integer
   arithmetic (`analysis/check_certificates.py`) and by the Lean kernel (`cert_*`)."
   Keep Lean names out of theorem statements (Carlet point 1). Lean names belong only in a final
   "Formalization" section and an appendix map. The current §5 sentence "Companion zero-Mathlib
   Lean 4 certificates are provided" undersells what is checked and oversells what is formal.
9. **Missing pieces a referee will ask for:**
   * a related-work paragraph: Carlet 2001 / Carlet–Sarkar on degree-refined divisibility, and
     Kavut, Maitra, Pasalic, Tarannikov and others on resilient nonlinearity in small n;
   * how Table 1 was produced (search ranges, what "standard RM energy cascade" means). That baseline
     is never defined.
10. **Authorship.** Your other papers are by "Daniel Ayomide Shittu, Rowan University". This one is
    "LizzoLizard and Neon". If Neon is an AI agent, most venues and arXiv will not accept it as an
    author. Move it to the acknowledgements and the `formalization.yaml` credits.

## B. Mathematical points to settle before sending it to anyone

1. **Kasami–Tokura transcription (Theorem 5).** The two normal forms, the range `3 ≤ μ ≤ min(r, n−r)`
   and the claim "y_j linearly independent" must be checked against KT70 Theorem 1, including its
   hypotheses on r. Everything in Theorems 5 and 7 (Case A) and Corollary 6 rests on it.
2. **`nl_{2-res}(11) = 992` "exact".** The upper bound 992 follows from Theorem 5. The equality needs
   an explicit 2-resilient 11-variable function with nl = 992 and a precise citation. "[SM00]" is
   given without a construction or page; verify it, or say "≤ 992".
3. **Novelty.** For every bound in Table 1, search for prior improvements over Sarkar–Maitra in
   these (n, t). Odd-n resilient bounds have a literature beyond SM00/Car01. Do this check the way
   the walsh-phase-rigidity draft did (Hou 1997, Covering Codes ch. 9) before calling any of them new.
4. **Lemma 2(2) (CI divisibility at a = 0).** "Induction on wt(a)" is not a proof. Cite the known
   facts instead (`2^t | wt(f)` for t-CI f, hence `2^{t+1} | W_f(0)`, plus the SM divisibility for
   a ≠ 0), or write the induction out.
5. **Theorem 7, Case C.** The proof uses only the single zero at a = 0 inside L. That is valid but
   wasteful: the ball zeros `e_i` with u_i = 0 also lie in L. Also say explicitly why weights strictly
   between M_0 and (3/2)M_0 do not occur (item A3(d)).
6. **Table 1 completeness.** "All odd n ≤ 101, 1 ≤ t ≤ 4 where the theorems strictly improve" is a
   claim about a search that is not in the repo. Add the script, or drop "all".
7. **Overlap with your own repos.** `general-odd-parseval` (published) and the `walsh-phase-rigidity`
   draft prove the same divisibility and phase-degree lemmas, for general and balanced functions.
   Cite them. The new title is close to the walsh-phase-rigidity draft's title ("General Walsh-Phase
   Rigidity and the Covering Radius of RM(1, n)"), so say how the papers differ.

## C. The Lean companion: what was wrong and what is still missing

**State as received.** It did not compile: the README admits it was never built. `lake build` with
Lean 4.15.0 gave about 25 errors:
* lemma names that do not exist in 4.15 (`Fin.zero_ne_succ`);
* a broken `parseval` algebra step;
* a nested induction with the wrong motive;
* three `decide` certificates that hit `maxRecDepth`.

`formalization.yaml` also listed eight theorems that do not exist (`walsh_diff1_div4`,
`resilient1_div8`, `resilient1_phase_pure_quad`, `resilient1_energy_obstruction`, …) and a hook,
`kasami_tokura_pure_cubic_wt_le`, that is not in the file.

**Fixed in this repo.** It now builds with no errors or warnings, no `sorry`, no `native_decide` and
no `set_option`. It has 29 theorems.
* `#print axioms`: `parseval` uses only `propext` and `Quot.sound`. The `cert_*` theorems use no
  axioms. `pure_homog_quad_wt_le` uses the named axiom `dickson_quad_wt_dichotomy`.
* `formalization.yaml` now lists only what exists.

**Still missing (the honest gap).** No Lean statement mentions resilience, correlation immunity or
nonlinearity together with a bound. The Lean proves Parseval, one algebraic step, one
Dickson-conditional weight bound, and integer inequalities. To make it a formalization of the
paper's theorems:

1. Reuse your own verified core instead of re-proving it. `walsh-phase-rigidity/lean/WalshPhaseRigidity.lean`
   and `directional-phase-rigidity/lean/SARCore.lean` already have the lemmas the paper's Lemmas 1–2 need:
   * `diffs_walshBool_dvd` (Lemma 1);
   * `phase_degree_le` (degree of the phase);
   * `rm_min_distance` (RM minimum weight).

   `SARCore.lean` also has quadratic-weight lemmas (`quadratic_weight_window`, `quadratic_plateaued`)
   that may discharge the Dickson axiom.
2. Prove the minimum-weight characterisation for RM(2,n). That is enough for Theorem 3 and removes
   the axiom. State Kasami–Tokura (and the 3/2 gap) as named, clearly marked axioms in a separate
   file, so that `#print axioms` shows exactly the classical inputs.
3. Add the end-to-end statements, e.g. `oneResilient_n15_nl_le : IsResilient 1 f → nl f ≤ 16288`.
   Then adopt the Challenge/Solution comparator layout and `verify.sh` from `general-odd-parseval`.
4. Certificates for n = 59 and n = 97 (Table 1) are not in the Lean yet. Add them.

## Suggested order of work

1. B1–B3 (literature and KT transcription). These decide what the paper can claim.
2. Rewrite per A1–A9: abstract, preliminaries with the classical theorems, notation table.
3. C1–C3 for Theorem 3 / Corollary 4 first. It is the cleanest end-to-end result: it needs only
   Dickson and Lemma 1.
4. Then add a LICENSE, CITATION.cff, CI workflow and Zenodo record, as in the sibling repos, and make
   the repo public.
