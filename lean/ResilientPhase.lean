/-
  ResilientPhase.lean

  Lean 4 (v4.15.0, no Mathlib) proof of the quadratic-phase results of
  "Walsh Phase Rigidity and Nonlinearity Bounds for Resilient Boolean Functions in
  Odd Dimensions":

    * Lemma 2.4 for t = 1, 2 (8 divides every Walsh value);
    * Lemma 3.2 (the quadratic lemma, which replaces Dickson's theorem);
    * Theorem 3.3 / Corollary 3.4: every 1-resilient f satisfies Pr[16 | W_f] ≥ 3/8, and
      nl(f) ≤ 16288 for every 1-resilient f on 15 variables;
    * Theorem 5.1 for t = 2 / Corollary 5.2: the same for 2nd-order correlation-immune
      (not necessarily balanced) f, and nl(f) ≤ 16288 on 15 variables.

  No `sorry`, no `native_decide`, no `set_option`, no custom axioms: the theorems use only
  `propext`, `Classical.choice` and `Quot.sound`. Dickson's theorem is not used. The vector, Walsh, difference and
  Reed–Muller infrastructure is `SARCore.lean` (copied unchanged from the published
  directional-phase-rigidity repository).
-/
import SARCore

namespace ResilientPhase

open SpectralArithmeticRigidity

/-! ## 1. Definitions -/

/-- `F` is `t`-resilient: `W_F(a) = 0` whenever `wt(a) ≤ t`. -/
def IsResilient {n : Nat} (t : Nat) (F : Vec n → Bool) : Prop :=
  ∀ a : Vec n, wt a ≤ t → walshBool F a = 0

/-- `F` is `t`-th order correlation immune: `W_F(a) = 0` whenever `1 ≤ wt(a) ≤ t`. -/
def IsCorrImmune {n : Nat} (t : Nat) (F : Vec n → Bool) : Prop :=
  ∀ a : Vec n, 1 ≤ wt a → wt a ≤ t → walshBool F a = 0

/-- The residue phase `Q_3(a) = W_F(a) / 8` (read modulo 2). -/
def phase3 {n : Nat} (F : Vec n → Bool) (a : Vec n) : Int := walshBool F a / 8

/-- Number of points where an integer function is even. -/
def evenCount {n : Nat} (g : Vec n → Int) : Int :=
  sumVecs (fun a => if g a % 2 = 0 then 1 else 0)

/-! ## 2. Hamming weight -/

theorem wt_cons {n : Nat} (b : Bool) (v : Vec n) :
    wt (consVec b v) = (if b then 1 else 0) + wt v := by
  show (if consVec b v ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) + wt (tailVec (consVec b v)) = _
  rw [tailVec_cons, consVec_head]

theorem wt_zeroVec : {n : Nat} → wt (zeroVec : Vec n) = 0
  | 0 => rfl
  | n + 1 => by
    show (if (zeroVec : Vec (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) +
      wt (tailVec (zeroVec : Vec (n + 1))) = 0
    rw [tailVec_zeroVec, wt_zeroVec]; rfl

theorem exists_true_of_wt_pos : {n : Nat} → (a : Vec n) → 0 < wt a → ∃ p : Fin n, a p = true
  | 0, _, h => by simp [wt] at h
  | n + 1, a, h => by
    rw [← consVec_eta a, wt_cons] at h
    by_cases h0 : a ⟨0, Nat.zero_lt_succ n⟩ = true
    · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    · rw [if_neg h0] at h
      obtain ⟨⟨k, hk⟩, hp⟩ := exists_true_of_wt_pos (tailVec a) (by omega)
      exact ⟨⟨k + 1, Nat.succ_lt_succ hk⟩, hp⟩

theorem eq_zero_of_wt_zero : {n : Nat} → (a : Vec n) → wt a = 0 → a = zeroVec
  | 0, a, _ => by funext i; exact Fin.elim0 i
  | n + 1, a, h => by
    rw [← consVec_eta a, wt_cons] at h
    have h0 : a ⟨0, Nat.zero_lt_succ n⟩ = false := by
      cases hc : a ⟨0, Nat.zero_lt_succ n⟩
      · rfl
      · rw [hc] at h; simp at h
    have ht : wt (tailVec a) = 0 := by rw [h0] at h; simpa using h
    have := eq_zero_of_wt_zero (tailVec a) ht
    rw [← consVec_eta a, h0, this]
    funext ⟨k, hk⟩; cases k <;> rfl

theorem basisVec_zero_eq {n : Nat} (h : 0 < n + 1) :
    (basisVec ⟨0, h⟩ : Vec (n + 1)) = consVec true zeroVec := by
  funext ⟨j, hj⟩
  cases j with
  | zero => simp [basisVec, consVec]
  | succ j => simp [basisVec, consVec, zeroVec, Fin.ext_iff]

theorem basisVec_succ_eq {n k : Nat} (hk : k + 1 < n + 1) :
    (basisVec ⟨k + 1, hk⟩ : Vec (n + 1)) =
      consVec false (basisVec ⟨k, Nat.lt_of_succ_lt_succ hk⟩) := by
  funext ⟨j, hj⟩
  cases j with
  | zero => simp [basisVec, consVec, Fin.ext_iff]
  | succ j => simp [basisVec, consVec, Fin.ext_iff]

/-- Removing a coordinate of the support lowers the weight by one. -/
theorem wt_xor_basis : {n : Nat} → (a : Vec n) → (p : Fin n) → a p = true →
    wt (xorVec a (basisVec p)) + 1 = wt a
  | 0, _, p, _ => Fin.elim0 p
  | n + 1, a, ⟨0, h0⟩, hp => by
    obtain ⟨b, v, rfl⟩ : ∃ b v, a = consVec b v := ⟨_, _, (consVec_eta a).symm⟩
    have hb : b = true := hp
    subst hb
    rw [basisVec_zero_eq, xorVec_cons, wt_cons, wt_cons, xorVec_zero_right]
    simp; omega
  | n + 1, a, ⟨k + 1, hk⟩, hp => by
    obtain ⟨b, v, rfl⟩ : ∃ b v, a = consVec b v := ⟨_, _, (consVec_eta a).symm⟩
    have hv : v ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = true := hp
    rw [basisVec_succ_eq, xorVec_cons, wt_cons, wt_cons, Bool.xor_false]
    have := wt_xor_basis v ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hv
    omega

theorem wt_basisVec {n : Nat} (p : Fin n) : wt (basisVec p) = 1 := by
  have h := wt_xor_basis (basisVec p) p (by simp [basisVec])
  rw [xorVec_self, wt_zeroVec] at h
  omega

/-- Two distinct basis vectors sum to a weight-2 vector. -/
theorem wt_basis_pair {n : Nat} (p q : Fin n) (hpq : p ≠ q) :
    wt (xorVec (basisVec q) (basisVec p)) = 2 := by
  have hp : xorVec (basisVec q) (basisVec p) p = true := by
    simp [xorVec, basisVec, hpq, Ne.symm hpq]
  have h := wt_xor_basis _ p hp
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right, wt_basisVec] at h
  omega

/-- The number of weight-0 vectors is 1 and the number of weight-1 vectors is `n`. -/
theorem count_wt01 : (n : Nat) →
    sumVecs (fun a : Vec n => if wt a = 0 then (1 : Int) else 0) = 1 ∧
    sumVecs (fun a : Vec n => if wt a = 1 then (1 : Int) else 0) = n
  | 0 => by simp [sumVecs, wt]
  | n + 1 => by
    obtain ⟨h0, h1⟩ := count_wt01 n
    have e0f : ∀ v : Vec n, (if wt (consVec false v) = 0 then (1 : Int) else 0) =
        (if wt v = 0 then 1 else 0) := by intro v; rw [wt_cons]; simp
    have e0t : ∀ v : Vec n, (if wt (consVec true v) = 0 then (1 : Int) else 0) = 0 := by
      intro v; rw [wt_cons]; simp
    have e1f : ∀ v : Vec n, (if wt (consVec false v) = 1 then (1 : Int) else 0) =
        (if wt v = 1 then 1 else 0) := by intro v; rw [wt_cons]; simp
    have e1t : ∀ v : Vec n, (if wt (consVec true v) = 1 then (1 : Int) else 0) =
        (if wt v = 0 then 1 else 0) := by intro v; rw [wt_cons]; simp
    refine ⟨?_, ?_⟩
    · show sumVecs (fun v => if wt (consVec false v) = 0 then (1 : Int) else 0) +
          sumVecs (fun v => if wt (consVec true v) = 0 then (1 : Int) else 0) = 1
      rw [sumVecs_congr e0f, sumVecs_congr e0t, sumVecs_const, h0]; omega
    · show sumVecs (fun v => if wt (consVec false v) = 1 then (1 : Int) else 0) +
          sumVecs (fun v => if wt (consVec true v) = 1 then (1 : Int) else 0) = ((n + 1 : Nat) : Int)
      rw [sumVecs_congr e1f, sumVecs_congr e1t, h1, h0]; omega

/-- A function invariant (mod 2) under every basis translation is constant (mod 2). -/
theorem const_of_basis_invariant {n : Nat} (Q : Vec n → Int)
    (h : ∀ (p : Fin n) (x : Vec n), (Q x - Q (xorVec x (basisVec p))) % 2 = 0) :
    ∀ a, (Q a - Q zeroVec) % 2 = 0 := by
  have key : ∀ m : Nat, ∀ a : Vec n, wt a ≤ m → (Q a - Q zeroVec) % 2 = 0 := by
    intro m
    induction m with
    | zero =>
      intro a ha
      rw [eq_zero_of_wt_zero a (by omega)]; simp
    | succ m ih =>
      intro a ha
      by_cases h0 : wt a = 0
      · rw [eq_zero_of_wt_zero a h0]; simp
      obtain ⟨p, hp⟩ := exists_true_of_wt_pos a (by omega)
      have hw := wt_xor_basis a p hp
      have h1 := ih (xorVec a (basisVec p)) (by omega)
      have h2 := h p a
      omega
  exact fun a => key (wt a) a (Nat.le_refl _)

/-! ## 3. Divisibility of the Walsh spectrum by 8 -/

theorem vec_xor_eq1 {n : Nat} (a u v : Vec n) :
    xorVec (xorVec (xorVec a u) v) v = xorVec a u := by
  funext i; simp only [xorVec]; cases a i <;> cases u i <;> cases v i <;> rfl

theorem vec_xor_eq2 {n : Nat} (a u : Vec n) :
    xorVec (xorVec a u) u = a := by
  funext i; simp only [xorVec]; cases a i <;> cases u i <;> rfl

theorem vec_xor_eq3 {n : Nat} (a u v : Vec n) :
    xorVec (xorVec (xorVec a u) v) u = xorVec a v := by
  funext i; simp only [xorVec]; cases a i <;> cases u i <;> cases v i <;> rfl

/-- The 2-fold difference along `u, v`, written out. -/
theorem diffs_two {n : Nat} (g : Vec n → Int) (u v b : Vec n) :
    diffs [u, v] g b =
      g b - g (xorVec b u) - (g (xorVec b v) - g (xorVec (xorVec b v) u)) := rfl

/-- **Divisibility (Lemma 2.4, t = 1, 2).** On `n ≥ 3` variables, if `8 ∣ W_F` on the Hamming ball of radius 1,
    then `8 ∣ W_F` everywhere. (Induction on `wt(a)` with 2-fold differences.) -/
theorem walsh_dvd8_of_ball {n : Nat} (hn : 3 ≤ n) (F : Vec n → Bool)
    (hball : ∀ a : Vec n, wt a ≤ 1 → (8 : Int) ∣ walshBool F a) :
    ∀ a : Vec n, (8 : Int) ∣ walshBool F a := by
  have key : ∀ m : Nat, ∀ a : Vec n, wt a ≤ m → (8 : Int) ∣ walshBool F a := by
    intro m
    induction m with
    | zero => intro a ha; exact hball a (by omega)
    | succ m ih =>
      intro a ha
      by_cases h1 : wt a ≤ 1
      · exact hball a h1
      obtain ⟨p, hp⟩ := exists_true_of_wt_pos a (by omega)
      have hwp := wt_xor_basis a p hp
      obtain ⟨q, hq⟩ := exists_true_of_wt_pos (xorVec a (basisVec p)) (by omega)
      have hwq := wt_xor_basis (xorVec a (basisVec p)) q hq
      have hqa : a q = true := by
        by_cases hqp : q = p
        · subst hqp; simp [xorVec, basisVec, hp] at hq
        · simpa [xorVec, basisVec, hqp] using hq
      have hwq' := wt_xor_basis a q hqa
      have hd := diffs_walshBool_dvd F [basisVec p, basisVec q] (by simp; omega)
        (xorVec (xorVec a (basisVec p)) (basisVec q))
      rw [diffs_two, vec_xor_eq3, vec_xor_eq1, vec_xor_eq2] at hd
      have e8 : (2 : Int) ^ ([basisVec p, basisVec q].length + 1) = 8 := rfl
      rw [e8] at hd
      have d1 := ih (xorVec (xorVec a (basisVec p)) (basisVec q)) (by omega)
      have d2 := ih (xorVec a (basisVec q)) (by omega)
      have d3 := ih (xorVec a (basisVec p)) (by omega)
      omega
  exact fun a => key (wt a) a (Nat.le_refl _)

/-! ## 4. The residue phase has degree at most 2 -/

/-- **Residue phase (Lemma 2.3, k = 3).** If `8 ∣ W_F` everywhere and `n ≥ 4`, every 3-fold difference of
    `W_F / 8` is even, i.e. `Q_3 = (W_F / 8) mod 2` has algebraic degree at most 2. -/
theorem phase3_degLe2 {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool)
    (h8 : ∀ a, (8 : Int) ∣ walshBool F a) : DegLe 2 (phase3 F) := by
  intro ds hlen a
  have hW : ∀ x, walshBool F x = 8 * phase3 F x :=
    fun x => (Int.mul_ediv_cancel' (h8 x)).symm
  have h16 := diffs_walshBool_dvd F ds (by omega) a
  rw [hlen, diffs_congr ds hW a, diffs_mul_left] at h16
  have e16 : (2 : Int) ^ (2 + 1 + 1) = 16 := rfl
  rw [e16] at h16
  obtain ⟨k, hk⟩ := h16
  omega

/-! ## 5. Powers of two -/

theorem int_pow2_of_dvd : (m : Nat) → (x : Int) → 0 < x → x ∣ (2 : Int) ^ m →
    ∃ j : Nat, x = (2 : Int) ^ j
  | 0, x, hx, h => ⟨0, by
      have := Int.eq_one_of_dvd_one (by omega) h
      rw [this]; rfl⟩
  | m + 1, x, hx, h => by
    by_cases hev : x % 2 = 0
    · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hy : y ∣ (2 : Int) ^ m := by
        rw [Int.pow_succ] at h
        obtain ⟨c, hc⟩ := h
        refine ⟨c, ?_⟩
        have : 2 * (2 : Int) ^ m = 2 * (y * c) := by
          rw [Int.mul_comm 2, hc, Int.mul_assoc]
        exact Int.eq_of_mul_eq_mul_left (by decide) this
      obtain ⟨j, hj⟩ := int_pow2_of_dvd m y (by omega) hy
      exact ⟨j + 1, by rw [hj, Int.pow_succ, Int.mul_comm]⟩
    · obtain ⟨k, hk⟩ := h
      have hx1 : x % 2 = 1 := by omega
      have hk2 : k % 2 = 0 := by
        have h2 : (x * k) % 2 = 0 := by
          rw [← hk, Int.pow_succ]; exact Int.mul_emod_left _ _
        rw [Int.mul_emod, hx1, Int.one_mul] at h2
        omega
      obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
      have hdiv : x ∣ (2 : Int) ^ m := ⟨k', by
        rw [Int.pow_succ] at hk
        have : (2 : Int) ^ m * 2 = (x * k') * 2 := by
          rw [hk, Int.mul_left_comm, Int.mul_comm 2 (x * k')]
        exact Int.eq_of_mul_eq_mul_right (by decide) this⟩
      exact int_pow2_of_dvd m x hx hdiv

theorem two_pow_le_of_lt' {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ (2 : Int) ^ b :=
  Int.le_of_dvd (two_pow_pos b) (two_pow_dvd_of_le h)

/-! ## 6. The quadratic lemma (replaces Dickson's theorem) -/

theorem walsh_at_zero {n : Nat} (g : Vec n → Int) : walsh g zeroVec = sumVecs g := by
  unfold walsh
  apply sumVecs_congr
  intro x
  rw [dot_zero_left]
  show g x * 1 = g x
  rw [Int.mul_one]

/-- For a quadratic phase, `Σ (-1)^Q` is `0` or `±` a power of two. -/
theorem quad_sum_pow2 {n : Nat} (Q : Vec n → Int) (hQ : DegLe 2 Q) :
    sumVecs (fun y => parSign (Q y)) = 0 ∨
      ∃ j : Nat, iabs (sumVecs (fun y => parSign (Q y))) = (2 : Int) ^ j := by
  obtain ⟨V, hV⟩ := quadratic_plateaued Q hQ
  generalize hW : walsh (fun y => parSign (Q y)) = W at hV
  have hpars : sumVecs (fun a => W a * W a) = (2 : Int) ^ n * (2 : Int) ^ n := by
    rw [← hW, walsh_parseval]
    have : ∀ x : Vec n, parSign (Q x) * parSign (Q x) = 1 := fun x => parSign_sq (Q x)
    rw [sumVecs_congr this, sumVecs_const, Int.mul_one]
  have hdvd : V * V ∣ (2 : Int) ^ n * (2 : Int) ^ n := by
    rw [← hpars]
    apply sumVecs_dvd
    intro a
    rcases hV a with h | h
    · have : W a = 0 := by unfold iabs at h; split at h <;> omega
      rw [this]; exact ⟨0, by simp⟩
    · have hs := iabs_sq (W a); rw [h] at hs; rw [hs]; exact Int.dvd_refl _
  have hS : W zeroVec = sumVecs (fun y => parSign (Q y)) := by rw [← hW, walsh_at_zero]
  rcases hV zeroVec with h | h
  · left; rw [← hS]; unfold iabs at h; split at h <;> omega
  · right
    rw [← hS, h]
    by_cases hV0 : V = 0
    · exfalso
      rw [hV0] at hdvd
      obtain ⟨c, hc⟩ := hdvd
      have := Int.mul_pos (two_pow_pos n) (two_pow_pos n)
      rw [hc] at this; simp at this
    have hVpos : 0 < V := by
      have := iabs_nonneg (W zeroVec); rw [h] at this; omega
    have hVd : V ∣ (2 : Int) ^ (n + n) := by
      rw [int_pow_add]
      exact Int.dvd_trans ⟨V, rfl⟩ hdvd
    exact int_pow2_of_dvd (n + n) V hVpos hVd

/-- The translation `x ↦ x ⊕ e_p` pairs off the points where `Q(x) ≢ Q(x ⊕ e_p)`. -/
theorem pairing_sum_zero {n : Nat} (Q : Vec n → Int) (e : Vec n) :
    sumVecs (fun x => if (Q x - Q (xorVec x e)) % 2 = 0 then 0 else parSign (Q x)) = 0 := by
  let f : Vec n → Int := fun x =>
    if (Q x - Q (xorVec x e)) % 2 = 0 then 0 else parSign (Q x)
  have hinv : ∀ x, xorVec (xorVec x e) e = x := fun x => by
    rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
  have hneg : ∀ x, f (xorVec x e) = -f x := by
    intro x
    simp only [f, hinv]
    by_cases h : (Q x - Q (xorVec x e)) % 2 = 0
    · rw [if_pos h, if_pos (by omega)]; rfl
    · rw [if_neg h, if_neg (by omega)]
      have : Q (xorVec x e) = Q x - (Q x - Q (xorVec x e)) := by omega
      rw [this, ← parSign_mul]
      have hm : parSign (Q x - Q (xorVec x e)) = -1 := by unfold parSign; rw [if_neg h]
      rw [hm]; omega
  have h1 := sumVecs_invol (fun x => xorVec x e) hinv f
  rw [sumVecs_congr hneg, sumVecs_neg] at h1
  show sumVecs f = 0
  omega

/-- **Quadratic lemma (Lemma 3.2).** Let `Q` have degree at most 2 (mod 2). Suppose that for every
    coordinate `p` there is a point `x` with `Q(x)` and `Q(x ⊕ e_p)` both even. Then
    `4 · Σ (-1)^Q ≥ -2^n`, i.e. `Q` is even on at least `3/8` of `F_2^n`. -/
theorem quad_sum_ge {n : Nat} (Q : Vec n → Int) (hQ : DegLe 2 Q)
    (hpair : ∀ p : Fin n, ∃ x, Q x % 2 = 0 ∧ Q (xorVec x (basisVec p)) % 2 = 0)
    (hsome : ∃ x, Q x % 2 = 0) :
    -(2 : Int) ^ n ≤ 4 * sumVecs (fun y => parSign (Q y)) := by
  -- Case 1: Q is invariant (mod 2) under every basis translation, hence constant and even.
  by_cases hall : ∀ (p : Fin n) (x : Vec n), (Q x - Q (xorVec x (basisVec p))) % 2 = 0
  · have hc := const_of_basis_invariant Q hall
    obtain ⟨x0, hx0⟩ := hsome
    have hall1 : ∀ y, parSign (Q y) = 1 := by
      intro y
      have hy : Q y % 2 = 0 := by have := hc y; have := hc x0; omega
      unfold parSign; rw [if_pos hy]
    rw [sumVecs_congr hall1, sumVecs_const]
    have := two_pow_pos n; omega
  -- Case 2: some direction `e_p` has a point where `Q(x) ≢ Q(x ⊕ e_p)`.
  have ⟨p, x1, hx1⟩ : ∃ (p : Fin n) (x : Vec n), (Q x - Q (xorVec x (basisVec p))) % 2 ≠ 0 := by
    apply Classical.byContradiction; intro hne; apply hall
    intro p x; apply Classical.byContradiction; intro h; exact hne ⟨p, x, h⟩
  obtain ⟨x0, hq0, hq1⟩ := hpair p
  let e := basisVec p
  let L : Vec n → Int := fun x => Q x - Q (xorVec x e)
  -- S equals the sum over the even set of L.
  let S := sumVecs (fun y => parSign (Q y))
  have hsplit : S = sumVecs (fun x => if L x % 2 = 0 then parSign (Q x) else 0) := by
    have h0 := pairing_sum_zero Q e
    have : ∀ x, parSign (Q x) = (if L x % 2 = 0 then parSign (Q x) else 0) +
        (if (Q x - Q (xorVec x e)) % 2 = 0 then 0 else parSign (Q x)) := by
      intro x; simp only [L]; split <;> simp
    show sumVecs (fun y => parSign (Q y)) = _
    rw [sumVecs_congr this, sumVecs_add, h0, Int.add_zero]
  -- L has degree ≤ 1 and an odd value, so it is odd on at least half the space.
  have hodd : (2 : Int) ^ n ≤ 2 ^ 1 * oddCount L := by
    apply rm_min_distance 1 L
    · intro ds hds a
      exact hQ (e :: ds) (by simp [hds]) a
    · exact ⟨x1, by show (Q x1 - Q (xorVec x1 (basisVec p))) % 2 = 1; omega⟩
  -- Lower bound: each even-set point contributes ≥ -1, and `x0` contributes +1.
  have hlow : ∀ x, (if L x % 2 = 0 then (-1 : Int) else 0) +
      (if isZeroVec (xorVec x0 x) then 2 else 0) ≤
      (if L x % 2 = 0 then parSign (Q x) else 0) := by
    intro x
    by_cases hx : isZeroVec (xorVec x0 x) = true
    · have : x0 = x := (xor_zero_iff x0 x).mp hx
      subst this
      have hL : L x0 % 2 = 0 := by simp only [L, e]; omega
      rw [if_pos hL, if_pos hx, if_pos hL]
      unfold parSign; rw [if_pos hq0]; omega
    · rw [if_neg hx]
      split
      · rcases parSign_cases (Q x) with h | h <;> omega
      · omega
  have hsum := sumVecs_mono hlow
  rw [sumVecs_add, sum_delta_at x0 (fun _ => (2 : Int))] at hsum
  have hcount : sumVecs (fun x => if L x % 2 = 0 then (-1 : Int) else 0) =
      oddCount L - (2 : Int) ^ n := by
    unfold oddCount
    have : ∀ x, (if L x % 2 = 0 then (-1 : Int) else 0) =
        (if L x % 2 = 1 then 1 else 0) - 1 := by
      intro x; split <;> split <;> omega
    rw [sumVecs_congr this, sumVecs_sub, sumVecs_const, Int.mul_one]
  rw [hcount, ← hsplit] at hsum
  -- hsum : oddCount L - 2^n + 2 ≤ S, and 2^n ≤ 2 * oddCount L.
  have hS2 : 2 * S ≥ -(2 : Int) ^ n + 4 := by
    have : (2 : Int) ^ 1 = 2 := rfl
    rw [this] at hodd; omega
  -- S is 0 or ± a power of two; a negative power of two above -2^(n-1) is ≥ -2^(n-2).
  rcases quad_sum_pow2 Q hQ with h0 | ⟨j, hj⟩
  · show -(2 : Int) ^ n ≤ 4 * S
    have : S = 0 := h0
    rw [this]; have := two_pow_pos n; omega
  · show -(2 : Int) ^ n ≤ 4 * S
    have hjS : iabs S = (2 : Int) ^ j := hj
    by_cases hneg : 0 ≤ S
    · have := two_pow_pos n; omega
    · have hSj : S = -(2 : Int) ^ j := by unfold iabs at hjS; rw [if_neg hneg] at hjS; omega
      by_cases hjn : j + 1 ≥ n
      · have h1 : (2 : Int) ^ n ≤ (2 : Int) ^ (j + 1) := two_pow_le_of_lt' hjn
        have h2 : (2 : Int) ^ (j + 1) = 2 * (2 : Int) ^ j := by
          rw [Int.pow_succ, Int.mul_comm]
        omega
      · have h1 : (2 : Int) ^ (j + 2) ≤ (2 : Int) ^ n := two_pow_le_of_lt' (by omega)
        have h2 : (2 : Int) ^ (j + 2) = 4 * (2 : Int) ^ j := by
          rw [int_pow_add, Int.mul_comm]; rfl
        omega

/-! ## 7. From the quadratic lemma to the energy bound -/

theorem sumVecs_parSign_eq {n : Nat} (Q : Vec n → Int) :
    sumVecs (fun y => parSign (Q y)) = 2 * evenCount Q - (2 : Int) ^ n := by
  unfold evenCount
  have : ∀ y, parSign (Q y) = 2 * (if Q y % 2 = 0 then (1 : Int) else 0) - 1 := by
    intro y; unfold parSign; split <;> omega
  rw [sumVecs_congr this, sumVecs_sub, sumVecs_mul_left, sumVecs_const, Int.mul_one]

theorem sq_le_sq_of_abs_le (w B : Int) (hlo : -B ≤ w) (hhi : w ≤ B) : w * w ≤ B * B := by
  have h1 : 0 ≤ B - w := by omega
  have h2 : 0 ≤ B + w := by omega
  have hmul : 0 ≤ (B - w) * (B + w) := Int.mul_nonneg h1 h2
  have hexp : (B - w) * (B + w) = B * B - w * w := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm w B]; omega
  omega

/-- **Energy bound.** Suppose `8 ∣ W_F` everywhere, `W_F = 0` at the `n` weight-one points,
    `|W_F| ≤ P` with `P ≡ 8 (mod 16)`, and `16 ∣ W_F` on at least `3/8` of the points. Then
    Parseval forces `8·4^n ≤ 8·2^n·P² − 3·2^n·(16P − 64) − 8n(P − 8)²`. -/
theorem energy_bound {n : Nat} (F : Vec n → Bool) (P : Int) (hP : P % 16 = 8)
    (hbd : ∀ a, -P ≤ walshBool F a ∧ walshBool F a ≤ P)
    (h8 : ∀ a, (8 : Int) ∣ walshBool F a)
    (hzero : ∀ a : Vec n, wt a = 1 → walshBool F a = 0)
    (hcount : 3 * (2 : Int) ^ n ≤ 8 * evenCount (phase3 F)) :
    8 * (2 : Int) ^ (2 * n) ≤
      8 * (2 : Int) ^ n * (P * P) - 3 * (2 : Int) ^ n * (16 * P - 64)
        - 8 * (n : Int) * ((P - 8) * (P - 8)) := by
  have hP8 : 8 ≤ P := by have := hbd zeroVec; omega
  have hpt : ∀ a, walshBool F a * walshBool F a ≤
      P * P - (16 * P - 64) * (if phase3 F a % 2 = 0 then 1 else 0)
        - (P - 8) * (P - 8) * (if wt a = 1 then 1 else 0) := by
    intro a
    have hb := hbd a
    have hd := h8 a
    by_cases hw : wt a = 1
    · have hz := hzero a hw
      have hq : phase3 F a % 2 = 0 := by simp [phase3, hz]
      rw [if_pos hq, if_pos hw, hz]
      have : P * P - (16 * P - 64) * 1 - (P - 8) * (P - 8) * 1 = 0 := by
        rw [Int.mul_one, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        rw [Int.mul_comm 8 P]; omega
      omega
    · rw [if_neg hw, Int.mul_zero, Int.sub_zero]
      by_cases hq : phase3 F a % 2 = 0
      · rw [if_pos hq, Int.mul_one]
        have h16 : (16 : Int) ∣ walshBool F a := by
          obtain ⟨k, hk⟩ := hd
          have : phase3 F a = k := by simp [phase3, hk]
          rw [this] at hq
          exact ⟨k / 2, by omega⟩
        have hsq := sq_le_sq_of_abs_le (walshBool F a) (P - 8)
          (by obtain ⟨k, hk⟩ := h16; omega) (by obtain ⟨k, hk⟩ := h16; omega)
        have : (P - 8) * (P - 8) = P * P - (16 * P - 64) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm 8 P]; omega
        omega
      · rw [if_neg hq, Int.mul_zero, Int.sub_zero]
        exact sq_le_sq_of_abs_le _ _ hb.1 hb.2
  have hsum := sumVecs_mono hpt
  rw [walshBool_parseval, sumVecs_sub, sumVecs_sub, sumVecs_const, sumVecs_mul_left,
    sumVecs_mul_left, (count_wt01 n).2] at hsum
  have hEC : sumVecs (fun x => if phase3 F x % 2 = 0 then (1 : Int) else 0) =
      evenCount (phase3 F) := rfl
  rw [hEC] at hsum
  -- hsum : 4^n ≤ 2^n P² − D·E − (P−8)²·n
  have hD : 0 ≤ 16 * P - 64 := by omega
  have hE := Int.mul_le_mul_of_nonneg_left hcount hD
  have e1 : (16 * P - 64) * (8 * evenCount (phase3 F)) =
      8 * ((16 * P - 64) * evenCount (phase3 F)) := by
    rw [Int.mul_left_comm]
  have e2 : (16 * P - 64) * (3 * (2 : Int) ^ n) = 3 * (2 : Int) ^ n * (16 * P - 64) := by
    rw [Int.mul_comm]
  have e3 : (2 : Int) ^ n * (P * P) = (2 : Int) ^ n * (P * P) := rfl
  have e4 : (P - 8) * (P - 8) * (n : Int) = (n : Int) * ((P - 8) * (P - 8)) := Int.mul_comm _ _
  have e5 : 8 * (2 : Int) ^ n * (P * P) = 8 * ((2 : Int) ^ n * (P * P)) := Int.mul_assoc _ _ _
  have e6 : 8 * (n : Int) * ((P - 8) * (P - 8)) = 8 * ((n : Int) * ((P - 8) * (P - 8))) :=
    Int.mul_assoc _ _ _
  rw [e1, e2] at hE
  rw [e4] at hsum
  rw [e5, e6]
  omega

/-! ## 8. Theorem 3.3 and Corollary 3.4 (1-resilient functions) -/

/-- **Theorem 3.3.** For a 1-resilient `F` on `n ≥ 4` variables, `8 ∣ W_F`, and `16 ∣ W_F`
    on at least `3/8` of `F_2^n`. -/
theorem resilient1_phase_count {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool)
    (hF : IsResilient 1 F) :
    (∀ a, (8 : Int) ∣ walshBool F a) ∧ 3 * (2 : Int) ^ n ≤ 8 * evenCount (phase3 F) := by
  have h8 := walsh_dvd8_of_ball (by omega) F (fun a ha => by rw [hF a ha]; exact ⟨0, rfl⟩)
  refine ⟨h8, ?_⟩
  have hQ := phase3_degLe2 hn F h8
  have hq : ∀ a : Vec n, wt a ≤ 1 → phase3 F a = 0 := by
    intro a ha; simp [phase3, hF a ha]
  have hpair : ∀ p : Fin n, ∃ x, phase3 F x % 2 = 0 ∧
      phase3 F (xorVec x (basisVec p)) % 2 = 0 := by
    intro p
    refine ⟨zeroVec, ?_, ?_⟩
    · rw [hq zeroVec (by rw [wt_zeroVec]; omega)]; rfl
    · rw [xorVec_zero_left, hq (basisVec p) (by rw [wt_basisVec]; omega)]; rfl
  have hge := quad_sum_ge (phase3 F) hQ hpair
    ⟨zeroVec, by rw [hq zeroVec (by rw [wt_zeroVec]; omega)]; rfl⟩
  rw [sumVecs_parSign_eq] at hge
  omega

/-- Energy form of Theorem 3.3: a 1-resilient `F` with `|W_F| ≤ P`, `P ≡ 8 (mod 16)`, satisfies
    `8·4^n ≤ 8·2^n·P² − 3·2^n·(16P − 64) − 8n(P − 8)²`. -/
theorem resilient1_energy {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsResilient 1 F)
    (P : Int) (hP : P % 16 = 8) (hbd : ∀ a, -P ≤ walshBool F a ∧ walshBool F a ≤ P) :
    8 * (2 : Int) ^ (2 * n) ≤
      8 * (2 : Int) ^ n * (P * P) - 3 * (2 : Int) ^ n * (16 * P - 64)
        - 8 * (n : Int) * ((P - 8) * (P - 8)) := by
  obtain ⟨h8, hc⟩ := resilient1_phase_count hn F hF
  exact energy_bound F P hP hbd h8 (fun a ha => hF a (by omega)) hc

/-- **Corollary 3.4.** No 1-resilient Boolean function on 15 variables has nonlinearity
    `≥ 16289`; that is, `nl_{1-res}(15) ≤ 16288`. -/
theorem resilient1_n15_nl (F : Vec 15 → Bool) (hF : IsResilient 1 F) :
    ¬ hasNonlinearityAtLeast 15 F 16289 := by
  intro hnl
  have hb := abs_walshBool_le_of_nl F 16289 190 hnl (by decide)
  have h8 := (resilient1_phase_count (by decide) F hF).1
  have hb' : ∀ a, -184 ≤ walshBool F a ∧ walshBool F a ≤ 184 := by
    intro a; obtain ⟨k, hk⟩ := h8 a; have := hb a; omega
  have := resilient1_energy (by decide) F hF 184 (by decide) hb'
  exact absurd this (by decide)

/-! ## 9. Theorem 5.1 (t = 2) and Corollary 5.2 (2nd-order correlation-immune functions) -/

theorem other_index {n : Nat} (hn : 2 ≤ n) (p : Fin n) : ∃ q : Fin n, q ≠ p := by
  by_cases h : p.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩

/-- **Theorem 5.1, t = 2.** For a 2nd-order correlation-immune `F` (balanced or not) on
    `n ≥ 4` variables, `8 ∣ W_F`, and `16 ∣ W_F` on at least `3/8` of `F_2^n`. -/
theorem ci2_phase_count {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsCorrImmune 2 F) :
    (∀ a, (8 : Int) ∣ walshBool F a) ∧ 3 * (2 : Int) ^ n ≤ 8 * evenCount (phase3 F) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := fun e => by have := congrArg Fin.val e; simp [p0, p1] at this
  -- 8 ∣ W_F(0), from the 2-fold difference along e_0, e_1 at 0.
  have hW0 : (8 : Int) ∣ walshBool F zeroVec := by
    have hd := diffs_walshBool_dvd F [basisVec p0, basisVec p1] (by simp; omega) zeroVec
    rw [diffs_two, xorVec_zero_left, xorVec_zero_left] at hd
    have e8 : (2 : Int) ^ ([basisVec p0, basisVec p1].length + 1) = 8 := rfl
    rw [e8] at hd
    have z0 := hF (basisVec p0) (by rw [wt_basisVec]; omega) (by rw [wt_basisVec]; omega)
    have z1 := hF (basisVec p1) (by rw [wt_basisVec]; omega) (by rw [wt_basisVec]; omega)
    have z01 := hF (xorVec (basisVec p1) (basisVec p0))
      (by rw [wt_basis_pair p0 p1 hp01]; omega) (by rw [wt_basis_pair p0 p1 hp01]; omega)
    rw [z0, z1, z01] at hd
    omega
  have h8 := walsh_dvd8_of_ball (by omega) F (fun a ha => by
    by_cases h0 : wt a = 0
    · rw [eq_zero_of_wt_zero a h0]; exact hW0
    · rw [hF a (by omega) (by omega)]; exact ⟨0, rfl⟩)
  refine ⟨h8, ?_⟩
  have hQ := phase3_degLe2 hn F h8
  have hq : ∀ a : Vec n, 1 ≤ wt a → wt a ≤ 2 → phase3 F a = 0 := by
    intro a h1 h2; simp [phase3, hF a h1 h2]
  have hpair : ∀ p : Fin n, ∃ x, phase3 F x % 2 = 0 ∧
      phase3 F (xorVec x (basisVec p)) % 2 = 0 := by
    intro p
    obtain ⟨q, hqp⟩ := other_index (by omega) p
    refine ⟨basisVec q, ?_, ?_⟩
    · rw [hq (basisVec q) (by rw [wt_basisVec]; omega) (by rw [wt_basisVec]; omega)]; rfl
    · rw [hq (xorVec (basisVec q) (basisVec p)) (by rw [wt_basis_pair p q (Ne.symm hqp)]; omega)
        (by rw [wt_basis_pair p q (Ne.symm hqp)]; omega)]; rfl
  have hge := quad_sum_ge (phase3 F) hQ hpair
    ⟨basisVec p0, by rw [hq (basisVec p0) (by rw [wt_basisVec]; omega) (by rw [wt_basisVec]; omega)]; rfl⟩
  rw [sumVecs_parSign_eq] at hge
  omega

/-- Energy form of Theorem 5.1 at `t = 2`. -/
theorem ci2_energy {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsCorrImmune 2 F)
    (P : Int) (hP : P % 16 = 8) (hbd : ∀ a, -P ≤ walshBool F a ∧ walshBool F a ≤ P) :
    8 * (2 : Int) ^ (2 * n) ≤
      8 * (2 : Int) ^ n * (P * P) - 3 * (2 : Int) ^ n * (16 * P - 64)
        - 8 * (n : Int) * ((P - 8) * (P - 8)) := by
  obtain ⟨h8, hc⟩ := ci2_phase_count hn F hF
  exact energy_bound F P hP hbd h8 (fun a ha => hF a (by omega) (by omega)) hc

/-- **Corollary 5.2.** No 2nd-order correlation-immune Boolean function on 15 variables
    (balanced or not) has nonlinearity `≥ 16289`. -/
theorem ci2_n15_nl (F : Vec 15 → Bool) (hF : IsCorrImmune 2 F) :
    ¬ hasNonlinearityAtLeast 15 F 16289 := by
  intro hnl
  have hb := abs_walshBool_le_of_nl F 16289 190 hnl (by decide)
  have h8 := (ci2_phase_count (by decide) F hF).1
  have hb' : ∀ a, -184 ≤ walshBool F a ∧ walshBool F a ≤ 184 := by
    intro a; obtain ⟨k, hk⟩ := h8 a; have := hb a; omega
  have := ci2_energy (by decide) F hF 184 (by decide) hb'
  exact absurd this (by decide)

/-! ## 10. Counting form: `16 ∣ W_F` on at least 3/8 of the points -/

theorem evenCount_phase3 {n : Nat} (F : Vec n → Bool) (h8 : ∀ a, (8 : Int) ∣ walshBool F a) :
    evenCount (phase3 F) =
      sumVecs (fun a => if walshBool F a % 16 = 0 then (1 : Int) else 0) := by
  unfold evenCount
  apply sumVecs_congr
  intro a
  obtain ⟨k, hk⟩ := h8 a
  have hp : phase3 F a = k := by
    unfold phase3; rw [hk]; exact Int.mul_ediv_cancel_left k (by decide)
  rw [hp, hk]
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

/-- Theorem 3.3, counting form: for 1-resilient `F` on `n ≥ 4` variables,
    `#{a : 16 ∣ W_F(a)} ≥ (3/8)·2^n`. -/
theorem resilient1_three_eighths {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool)
    (hF : IsResilient 1 F) :
    3 * (2 : Int) ^ n ≤ 8 * sumVecs (fun a => if walshBool F a % 16 = 0 then (1 : Int) else 0) := by
  obtain ⟨h8, hc⟩ := resilient1_phase_count hn F hF
  rw [← evenCount_phase3 F h8]; exact hc

/-- Theorem 5.1 (t = 2), counting form. -/
theorem ci2_three_eighths {n : Nat} (hn : 4 ≤ n) (F : Vec n → Bool) (hF : IsCorrImmune 2 F) :
    3 * (2 : Int) ^ n ≤ 8 * sumVecs (fun a => if walshBool F a % 16 = 0 then (1 : Int) else 0) := by
  obtain ⟨h8, hc⟩ := ci2_phase_count hn F hF
  rw [← evenCount_phase3 F h8]; exact hc

/-- Lemma 2.4 (t = 1): `8 ∣ W_F` for every 1-resilient `F` on `n ≥ 3` variables. -/
theorem resilient1_walsh_dvd8 {n : Nat} (hn : 3 ≤ n) (F : Vec n → Bool) (hF : IsResilient 1 F) :
    ∀ a : Vec n, (8 : Int) ∣ walshBool F a :=
  walsh_dvd8_of_ball hn F (fun a ha => by rw [hF a ha]; exact ⟨0, rfl⟩)

/-- **Corollary 3.4 (n = 9).** No 1-resilient Boolean function on 9 variables has nonlinearity
    `≥ 241`; that is, `nl_{1-res}(9) ≤ 240`. -/
theorem resilient1_n9_nl (F : Vec 9 → Bool) (hF : IsResilient 1 F) :
    ¬ hasNonlinearityAtLeast 9 F 241 := by
  intro hnl
  have hb := abs_walshBool_le_of_nl F 241 30 hnl (by decide)
  have h8 := (resilient1_phase_count (by decide) F hF).1
  have hb' : ∀ a, -24 ≤ walshBool F a ∧ walshBool F a ≤ 24 := by
    intro a; obtain ⟨k, hk⟩ := h8 a; have := hb a; omega
  have := resilient1_energy (by decide) F hF 24 (by decide) hb'
  exact absurd this (by decide)

/-- **Corollary 5.2 (n = 9).** No 2nd-order correlation-immune Boolean function on 9 variables
    (balanced or not) has nonlinearity `≥ 241`. -/
theorem ci2_n9_nl (F : Vec 9 → Bool) (hF : IsCorrImmune 2 F) :
    ¬ hasNonlinearityAtLeast 9 F 241 := by
  intro hnl
  have hb := abs_walshBool_le_of_nl F 241 30 hnl (by decide)
  have h8 := (ci2_phase_count (by decide) F hF).1
  have hb' : ∀ a, -24 ≤ walshBool F a ∧ walshBool F a ≤ 24 := by
    intro a; obtain ⟨k, hk⟩ := h8 a; have := hb a; omega
  have := ci2_energy (by decide) F hF 24 (by decide) hb'
  exact absurd this (by decide)

end ResilientPhase
