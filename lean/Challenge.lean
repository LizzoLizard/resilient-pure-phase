/-
  Challenge.lean: the statements proved in this repository, each with `sorry`.
  Together with `ChallengeDefs.lean` this is everything a reader has to trust;
  `check_comparator.sh` checks that `Solution.lean` proves exactly these statements.
-/
import ChallengeDefs

namespace ResilientChallenge

/-- Lemma 2.4 (t = 1): `8 ∣ W_F` for every 1-resilient `F` on `n ≥ 3` variables. -/
theorem resilient1_walsh_dvd8 {n : Nat} (hn : 3 ≤ n) (F : Vec n → Bool) (hF : IsResilient 1 F) :
    ∀ a : Vec n, (8 : Int) ∣ walshBool F a := by
  sorry

/-- **Theorem 3.3.** For 1-resilient `F` on `n ≥ 4` variables, `16 ∣ W_F(a)` for at least
    `(3/8)·2^n` points `a`. -/
theorem resilient1_three_eighths {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool)
    (hF : IsResilient 1 F) :
    3 * (2 : Int) ^ n ≤ 8 * sumVecs (fun a => if walshBool F a % 16 = 0 then (1 : Int) else 0) := by
  sorry

/-- Theorem 3.3, energy form: if `F` is 1-resilient on `n ≥ 4` variables and `|W_F| ≤ P` with
    `P ≡ 8 (mod 16)`, then `8·4^n ≤ 8·2^n·P² − 3·2^n·(16P − 64) − 8n(P − 8)²`. -/
theorem resilient1_energy {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsResilient 1 F)
    (P : Int) (hP : P % 16 = 8) (hbd : ∀ a, -P ≤ walshBool F a ∧ walshBool F a ≤ P) :
    8 * (2 : Int) ^ (2 * n) ≤
      8 * (2 : Int) ^ n * (P * P) - 3 * (2 : Int) ^ n * (16 * P - 64)
        - 8 * (n : Int) * ((P - 8) * (P - 8)) := by
  sorry

/-- **Corollary 3.4.** No 1-resilient Boolean function on 15 variables has nonlinearity
    `≥ 16289`: `nl_{1-res}(15) ≤ 16288`. -/
theorem resilient1_n15_nl (F : Vec 15 → Bool) (hF : IsResilient 1 F) :
    ¬ hasNonlinearityAtLeast 15 F 16289 := by
  sorry

/-- **Theorem 5.1, t = 2.** For 2nd-order correlation-immune `F` (balanced or not) on `n ≥ 4`
    variables, `16 ∣ W_F(a)` for at least `(3/8)·2^n` points `a`. -/
theorem ci2_three_eighths {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsCorrImmune 2 F) :
    3 * (2 : Int) ^ n ≤ 8 * sumVecs (fun a => if walshBool F a % 16 = 0 then (1 : Int) else 0) := by
  sorry

/-- Theorem 5.1 (t = 2), energy form. -/
theorem ci2_energy {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsCorrImmune 2 F)
    (P : Int) (hP : P % 16 = 8) (hbd : ∀ a, -P ≤ walshBool F a ∧ walshBool F a ≤ P) :
    8 * (2 : Int) ^ (2 * n) ≤
      8 * (2 : Int) ^ n * (P * P) - 3 * (2 : Int) ^ n * (16 * P - 64)
        - 8 * (n : Int) * ((P - 8) * (P - 8)) := by
  sorry

/-- **Corollary 5.2.** No 2nd-order correlation-immune Boolean function on 15 variables
    (balanced or not) has nonlinearity `≥ 16289`. -/
theorem ci2_n15_nl (F : Vec 15 → Bool) (hF : IsCorrImmune 2 F) :
    ¬ hasNonlinearityAtLeast 15 F 16289 := by
  sorry

/-- **Corollary 3.4 (n = 9).** `nl_{1-res}(9) ≤ 240`. -/
theorem resilient1_n9_nl (F : Vec 9 → Bool) (hF : IsResilient 1 F) :
    ¬ hasNonlinearityAtLeast 9 F 241 := by
  sorry

/-- **Corollary 5.2 (n = 9).** No 2nd-order correlation-immune function on 9 variables has
    nonlinearity `≥ 241`. -/
theorem ci2_n9_nl (F : Vec 9 → Bool) (hF : IsCorrImmune 2 F) :
    ¬ hasNonlinearityAtLeast 9 F 241 := by
  sorry

end ResilientChallenge
