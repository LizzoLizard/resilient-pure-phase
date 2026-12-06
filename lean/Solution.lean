/-
  Solution.lean: proofs of the statements in `Challenge.lean`.

  The proofs are in `ResilientPhase.lean` (on top of `SARCore.lean`). Their definitions are
  written out separately from `ChallengeDefs.lean`, so the first section shows the two sets of
  definitions agree; each challenge statement is then rewritten and closed.
-/
import ChallengeDefs
import ResilientPhase

namespace ResilientChallenge

/-! ## Bridge: the challenge definitions agree with those of `SARCore` -/


private theorem sumVecs_eq : ∀ {n : Nat} (g : Vec n → Int),
    sumVecs g = SpectralArithmeticRigidity.sumVecs g
  | 0, _ => rfl
  | _ + 1, g => by
    rw [sumVecs, SpectralArithmeticRigidity.sumVecs, sumVecs_eq, sumVecs_eq]; rfl

private theorem sumVecs_fn : @sumVecs = @SpectralArithmeticRigidity.sumVecs := by
  funext n g; exact sumVecs_eq g

private theorem dot_eq : ∀ {n : Nat} (a x : Vec n), dot a x = SpectralArithmeticRigidity.dot a x
  | 0, _, _ => rfl
  | _ + 1, a, x => by
    rw [dot, SpectralArithmeticRigidity.dot, dot_eq]; rfl

private theorem dot_fn : @dot = @SpectralArithmeticRigidity.dot := by
  funext n a x; exact dot_eq a x

private theorem wt_eq : ∀ {n : Nat} (a : Vec n), wt a = SpectralArithmeticRigidity.wt a
  | 0, _ => rfl
  | _ + 1, a => by
    rw [wt, SpectralArithmeticRigidity.wt, wt_eq]; rfl

private theorem wt_fn : @wt = @SpectralArithmeticRigidity.wt := by
  funext n a; exact wt_eq a

private theorem sign_fn : sign = SpectralArithmeticRigidity.sign := by
  funext b; rfl

private theorem walsh_fn : @walsh = @SpectralArithmeticRigidity.walsh := by
  funext n g a
  unfold walsh SpectralArithmeticRigidity.walsh
  rw [sumVecs_fn, dot_fn, sign_fn]

private theorem walshBool_fn : @walshBool = @SpectralArithmeticRigidity.walshBool := by
  funext n F a
  unfold walshBool SpectralArithmeticRigidity.walshBool
  rw [walsh_fn, sign_fn]

private theorem affine_fn : @affine = @SpectralArithmeticRigidity.affine := by
  funext n a c x
  unfold affine SpectralArithmeticRigidity.affine
  rw [dot_fn]

private theorem hasNonlinearityAtLeast_fn :
    hasNonlinearityAtLeast = SpectralArithmeticRigidity.hasNonlinearityAtLeast := by
  funext n F d
  unfold hasNonlinearityAtLeast SpectralArithmeticRigidity.hasNonlinearityAtLeast hammingDist
    SpectralArithmeticRigidity.hammingDist
  rw [sumVecs_fn, affine_fn]

private theorem IsResilient_fn : @IsResilient = @ResilientPhase.IsResilient := by
  funext n t F
  unfold IsResilient ResilientPhase.IsResilient
  rw [wt_fn, walshBool_fn]

private theorem IsCorrImmune_fn : @IsCorrImmune = @ResilientPhase.IsCorrImmune := by
  funext n t F
  unfold IsCorrImmune ResilientPhase.IsCorrImmune
  rw [wt_fn, walshBool_fn]

/-! ## The challenge statements -/

/-- Lemma 2.4 (t = 1): `8 ∣ W_F` for every 1-resilient `F` on `n ≥ 3` variables. -/
theorem resilient1_walsh_dvd8 {n : Nat} (hn : 3 ≤ n) (F : Vec n → Bool) (hF : IsResilient 1 F) :
    ∀ a : Vec n, (8 : Int) ∣ walshBool F a := by
  rw [walshBool_fn, IsResilient_fn] at *
  exact ResilientPhase.resilient1_walsh_dvd8 hn F hF

/-- **Theorem 3.3.** For 1-resilient `F` on `n ≥ 4` variables, `16 ∣ W_F(a)` for at least
    `(3/8)·2^n` points `a`. -/
theorem resilient1_three_eighths {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool)
    (hF : IsResilient 1 F) :
    3 * (2 : Int) ^ n ≤ 8 * sumVecs (fun a => if walshBool F a % 16 = 0 then (1 : Int) else 0) := by
  rw [walshBool_fn, IsResilient_fn, sumVecs_fn] at *
  exact ResilientPhase.resilient1_three_eighths hn F hF

/-- Theorem 3.3, energy form: if `F` is 1-resilient on `n ≥ 4` variables and `|W_F| ≤ P` with
    `P ≡ 8 (mod 16)`, then `8·4^n ≤ 8·2^n·P² − 3·2^n·(16P − 64) − 8n(P − 8)²`. -/
theorem resilient1_energy {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsResilient 1 F)
    (P : Int) (hP : P % 16 = 8) (hbd : ∀ a, -P ≤ walshBool F a ∧ walshBool F a ≤ P) :
    8 * (2 : Int) ^ (2 * n) ≤
      8 * (2 : Int) ^ n * (P * P) - 3 * (2 : Int) ^ n * (16 * P - 64)
        - 8 * (n : Int) * ((P - 8) * (P - 8)) := by
  rw [walshBool_fn, IsResilient_fn] at *
  exact ResilientPhase.resilient1_energy hn F hF P hP hbd

/-- **Corollary 3.4.** No 1-resilient Boolean function on 15 variables has nonlinearity
    `≥ 16289`: `nl_{1-res}(15) ≤ 16288`. -/
theorem resilient1_n15_nl (F : Vec 15 → Bool) (hF : IsResilient 1 F) :
    ¬ hasNonlinearityAtLeast 15 F 16289 := by
  rw [IsResilient_fn, hasNonlinearityAtLeast_fn] at *
  exact ResilientPhase.resilient1_n15_nl F hF

/-- **Theorem 5.1, t = 2.** For 2nd-order correlation-immune `F` (balanced or not) on `n ≥ 4`
    variables, `16 ∣ W_F(a)` for at least `(3/8)·2^n` points `a`. -/
theorem ci2_three_eighths {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsCorrImmune 2 F) :
    3 * (2 : Int) ^ n ≤ 8 * sumVecs (fun a => if walshBool F a % 16 = 0 then (1 : Int) else 0) := by
  rw [walshBool_fn, IsCorrImmune_fn, sumVecs_fn] at *
  exact ResilientPhase.ci2_three_eighths hn F hF

/-- Theorem 5.1 (t = 2), energy form. -/
theorem ci2_energy {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsCorrImmune 2 F)
    (P : Int) (hP : P % 16 = 8) (hbd : ∀ a, -P ≤ walshBool F a ∧ walshBool F a ≤ P) :
    8 * (2 : Int) ^ (2 * n) ≤
      8 * (2 : Int) ^ n * (P * P) - 3 * (2 : Int) ^ n * (16 * P - 64)
        - 8 * (n : Int) * ((P - 8) * (P - 8)) := by
  rw [walshBool_fn, IsCorrImmune_fn] at *
  exact ResilientPhase.ci2_energy hn F hF P hP hbd

/-- **Corollary 5.2.** No 2nd-order correlation-immune Boolean function on 15 variables
    (balanced or not) has nonlinearity `≥ 16289`. -/
theorem ci2_n15_nl (F : Vec 15 → Bool) (hF : IsCorrImmune 2 F) :
    ¬ hasNonlinearityAtLeast 15 F 16289 := by
  rw [IsCorrImmune_fn, hasNonlinearityAtLeast_fn] at *
  exact ResilientPhase.ci2_n15_nl F hF

/-- **Corollary 3.4 (n = 9).** `nl_{1-res}(9) ≤ 240`. -/
theorem resilient1_n9_nl (F : Vec 9 → Bool) (hF : IsResilient 1 F) :
    ¬ hasNonlinearityAtLeast 9 F 241 := by
  rw [IsResilient_fn, hasNonlinearityAtLeast_fn] at *
  exact ResilientPhase.resilient1_n9_nl F hF

/-- **Corollary 5.2 (n = 9).** No 2nd-order correlation-immune function on 9 variables has
    nonlinearity `≥ 241`. -/
theorem ci2_n9_nl (F : Vec 9 → Bool) (hF : IsCorrImmune 2 F) :
    ¬ hasNonlinearityAtLeast 9 F 241 := by
  rw [IsCorrImmune_fn, hasNonlinearityAtLeast_fn] at *
  exact ResilientPhase.ci2_n9_nl F hF

end ResilientChallenge
