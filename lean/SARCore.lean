/-
  SARCore.lean: first module of the pure-Lean 4.15.0 proof (no Mathlib, no sorry, no
  native_decide, no set_option, no custom axioms) for the monograph "Spectral Geometry and
  Arithmetic Rigidity of Boolean Functions" (D. A. Shittu, 2026).

  Sections 0-8 are the proof file of "General Walsh-Phase Rigidity" (local draft), which itself
  contains the "General Odd Parseval" v3.0.0 proof file (doi:10.5281/zenodo.24658042). They are
  unchanged apart from the namespace, making `iabs` public and dropping `private` (so the later
  modules can use the helper lemmas). Section 9 is new; it formalizes the monograph results
  listed at its head. README.md maps monograph numbering to Lean names.

  The proof is split into the import chain SARCore -> SARQuintic0 -> SARQuintic2 ->
  SARQuintic4 -> SARMonograph -> SARExamples -> SARQuinticCounts -> SARQuarticCounts ->
  SpectralArithmeticRigidity only because the kernel evaluations (quintic and quartic
  catalogues, worked examples) exceed the per-file kernel budget when kept in one file.
-/



namespace SpectralArithmeticRigidity

/-! ## Section 0: Pure-`Init` Arithmetic Helpers -/

theorem int_pow_add (a : Int) (m : Nat) : ∀ k : Nat, a ^ (m + k) = a ^ m * a ^ k
  | 0 => by change a ^ m = a ^ m * 1; rw [Int.mul_one]
  | k + 1 => by
    have : m + (k + 1) = (m + k) + 1 := by omega
    rw [this, Int.pow_succ, int_pow_add a m k, Int.pow_succ, Int.mul_assoc]

theorem two_pow_pos (k : Nat) : (0 : Int) < (2 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem two_pow_lt_of_lt {a b : Nat} (h : a < b) : (2 : Int) ^ a < (2 : Int) ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [Int.pow_succ]
    by_cases heq : a = b
    · subst heq; have := two_pow_pos a; omega
    · have := ih (by omega); have := two_pow_pos b; omega

theorem two_pow_dvd_of_le {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ∣ (2 : Int) ^ b := by
  have : b = a + (b - a) := by omega
  conv => rhs; rw [this, int_pow_add]
  exact ⟨(2 : Int) ^ (b - a), rfl⟩

theorem dvd_mul_right_of_dvd {a b c : Int} (h : a ∣ b) : a ∣ b * c := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t * c, by rw [ht, Int.mul_assoc]⟩

theorem lin_energy_eq (N d A C : Int) :
    N * A - (A - C) * d = (N - d) * A + d * C := by
  simp only [Int.sub_mul]
  rw [Int.mul_comm A d, Int.mul_comm C d]
  omega

theorem lin_energy_sub1_eq (N d A C : Int) :
    N * A - (A - C) * d - C = (N - d) * A + (d - 1) * C := by
  simp only [Int.sub_mul, Int.one_mul]
  rw [Int.mul_comm A d, Int.mul_comm C d]
  omega

theorem nat_two_pow_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h1
    exact h1

theorem sq_sub_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega

theorem sq_add_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

theorem sq_le_of_abs_le {z B : Int} (hlo : -B ≤ z) (hhi : z ≤ B) : z * z ≤ B * B := by
  have h := Int.mul_nonneg (show 0 ≤ B - z by omega) (show 0 ≤ B + z by omega)
  simp only [Int.sub_mul, Int.mul_add, Int.mul_comm z B] at h
  omega

/-! ## Section 1: Textbook Definitions & Sum Algebra -/

/-- Boolean vectors `F_2^n`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- Sign encoding: `false ↦ +1`, `true ↦ -1`. -/
def sign (b : Bool) : Int := if b then -1 else 1

/-- Zero vector in `F_2^n`. -/
def zeroVec {n : Nat} : Vec n := fun _ => false

/-- Bitwise XOR on `F_2^n`. -/
def xorVec {n : Nat} (a b : Vec n) : Vec n := fun i => xor (a i) (b i)

/-- Standard basis vector `e_p` in `F_2^n`. -/
def basisVec {n : Nat} (p : Fin n) : Vec n := fun i => decide (i = p)

/-- Prepend a Boolean coordinate to a vector in `F_2^n`. -/
def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => v ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Drop the first coordinate of a vector in `F_2^(n+1)`. -/
def tailVec {n : Nat} (v : Vec (n + 1)) : Vec n :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Computable zero-vector test (avoids any `Decidable` instance on `Fin n → Bool`). -/
def isZeroVec : {n : Nat} → Vec n → Bool
  | 0, _ => true
  | _ + 1, v => !(v ⟨0, Nat.zero_lt_succ _⟩) && isZeroVec (tailVec v)

/-- Sum of an integer-valued function over all `2^n` vectors of `F_2^n`. -/
def sumVecs : {n : Nat} → (Vec n → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | _ + 1, g =>
    sumVecs (fun v => g (consVec false v)) +
    sumVecs (fun v => g (consVec true v))

/-- Inner product modulo 2 on `F_2^n`. -/
def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, a, x =>
    xor (a ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩)
        (dot (tailVec a) (tailVec x))

/-- Hamming weight `|{x ∈ F_2^n : F(x) = true}|`. -/
def hammingWeight {n : Nat} (F : Vec n → Bool) : Int :=
  sumVecs (fun x => if F x then 1 else 0)

/-- Hamming distance `|{x ∈ F_2^n : F(x) ≠ G(x)}|`. -/
def hammingDist {n : Nat} (F G : Vec n → Bool) : Int :=
  sumVecs (fun x => if F x != G x then 1 else 0)

/-- Affine Boolean function `x ↦ (a · x) ⊕ c`. -/
def affine {n : Nat} (a : Vec n) (c : Bool) (x : Vec n) : Bool :=
  xor (dot a x) c

/-- Balancedness: `2 * hammingWeight F = 2^n`. -/
def isBalanced (n : Nat) (F : Vec n → Bool) : Prop :=
  2 * hammingWeight F = (2 : Int) ^ n

/-- Nonlinearity at least `d`: distance to every affine function is `≥ d`. -/
def hasNonlinearityAtLeast (n : Nat) (F : Vec n → Bool) (d : Int) : Prop :=
  ∀ (a : Vec n) (c : Bool), d ≤ hammingDist F (affine a c)

/-- Walsh–Hadamard transform `W_g(a) = ∑_{x ∈ F_2^n} g(x) (-1)^{a · x}`. -/
def walsh {n : Nat} (g : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun x => g x * sign (dot a x))

/-- Walsh–Hadamard transform of a Boolean function `F`. -/
def walshBool {n : Nat} (F : Vec n → Bool) (a : Vec n) : Int :=
  walsh (fun x => sign (F x)) a

/-- Count of points `a ∈ F_2^n` where `g(a)` is odd (`g a % 2 = 1`). -/
def oddCount {n : Nat} (g : Vec n → Int) : Int :=
  sumVecs (fun a => if g a % 2 = 1 then 1 else 0)

/-! ### Elementary `Vec` & `sumVecs` Lemmas -/

theorem consVec_head {n : Nat} (b : Bool) (v : Vec n) :
    consVec b v ⟨0, Nat.zero_lt_succ n⟩ = b := rfl

theorem tailVec_cons {n : Nat} (b : Bool) (v : Vec n) :
    tailVec (consVec b v) = v := by
  funext ⟨k, hk⟩; rfl

theorem tailVec_zeroVec {n : Nat} :
    tailVec (zeroVec : Vec (n + 1)) = (zeroVec : Vec n) := rfl

theorem consVec_eta {n : Nat} (v : Vec (n + 1)) :
    consVec (v ⟨0, Nat.zero_lt_succ n⟩) (tailVec v) = v := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => rfl

theorem zeroVec_cons {n : Nat} :
    (zeroVec : Vec (n + 1)) = consVec false zeroVec := by
  funext ⟨k, hk⟩; cases k <;> rfl

theorem isZeroVec_true_iff : {n : Nat} → (a : Vec n) →
    (isZeroVec a = true ↔ a = zeroVec)
  | 0, a => by
    constructor
    · intro _; funext i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, a => by
    constructor
    · intro h
      simp only [isZeroVec, Bool.and_eq_true, Bool.not_eq_true'] at h
      have ht := (isZeroVec_true_iff (tailVec a)).mp h.2
      funext ⟨k, hk⟩
      cases k with
      | zero => exact h.1
      | succ k' => exact congrFun ht ⟨k', Nat.lt_of_succ_lt_succ hk⟩
    · intro h; subst h
      simp only [isZeroVec, zeroVec, tailVec_zeroVec, Bool.not_false, Bool.true_and]
      exact (isZeroVec_true_iff (zeroVec : Vec n)).mpr rfl

theorem isZeroVec_zero {n : Nat} : isZeroVec (zeroVec : Vec n) = true :=
  (isZeroVec_true_iff zeroVec).mpr rfl

theorem xorVec_cons {n : Nat} (b1 b2 : Bool) (v1 v2 : Vec n) :
    xorVec (consVec b1 v1) (consVec b2 v2) = consVec (xor b1 b2) (xorVec v1 v2) := by
  funext ⟨k, hk⟩
  cases k with
  | zero => rfl
  | succ k => rfl

theorem xorVec_comm {n : Nat} (a b : Vec n) : xorVec a b = xorVec b a := by
  funext i; exact Bool.xor_comm (a i) (b i)

theorem xorVec_assoc {n : Nat} (a b c : Vec n) :
    xorVec (xorVec a b) c = xorVec a (xorVec b c) := by
  funext i; exact Bool.xor_assoc (a i) (b i) (c i)

theorem xorVec_self {n : Nat} (a : Vec n) : xorVec a a = zeroVec := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_zero_right {n : Nat} (a : Vec n) : xorVec a zeroVec = a := by
  funext i; simp [xorVec, zeroVec]

theorem xorVec_zero_left {n : Nat} (a : Vec n) : xorVec zeroVec a = a := by
  funext i; simp [xorVec, zeroVec]

theorem dot_cons {n : Nat} (b1 b2 : Bool) (v1 v2 : Vec n) :
    dot (consVec b1 v1) (consVec b2 v2) = xor (b1 && b2) (dot v1 v2) := rfl

theorem dot_zero_left : {n : Nat} → (x : Vec n) → dot zeroVec x = false
  | 0, _ => rfl
  | _ + 1, x => by
    unfold dot
    rw [tailVec_zeroVec, dot_zero_left (tailVec x)]
    rfl

theorem dot_zero_right : {n : Nat} → (a : Vec n) → dot a zeroVec = false
  | 0, _ => rfl
  | _ + 1, a => by
    unfold dot
    rw [tailVec_zeroVec, dot_zero_right (tailVec a)]
    simp [zeroVec]

theorem dot_comm : {n : Nat} → (a b : Vec n) → dot a b = dot b a
  | 0, _, _ => rfl
  | _ + 1, a, b => by
    unfold dot
    rw [Bool.and_comm, dot_comm (tailVec a) (tailVec b)]

theorem dot_xor_left : {n : Nat} → (a b x : Vec n) →
    dot (xorVec a b) x = xor (dot a x) (dot b x)
  | 0, _, _, _ => rfl
  | _ + 1, a, b, x => by
    have ih := dot_xor_left (tailVec a) (tailVec b) (tailVec x)
    have ht : tailVec (xorVec a b) = xorVec (tailVec a) (tailVec b) := rfl
    unfold dot
    rw [ht, ih]
    change xor (xor (a ⟨0, Nat.zero_lt_succ _⟩) (b ⟨0, Nat.zero_lt_succ _⟩) && x ⟨0, Nat.zero_lt_succ _⟩)
               (xor (dot (tailVec a) (tailVec x)) (dot (tailVec b) (tailVec x))) =
           xor (xor (a ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩) (dot (tailVec a) (tailVec x)))
               (xor (b ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩) (dot (tailVec b) (tailVec x)))
    cases a ⟨0, Nat.zero_lt_succ _⟩ <;> cases b ⟨0, Nat.zero_lt_succ _⟩ <;>
      cases x ⟨0, Nat.zero_lt_succ _⟩ <;> cases dot (tailVec a) (tailVec x) <;>
      cases dot (tailVec b) (tailVec x) <;> rfl

theorem dot_xor_right {n : Nat} (a x y : Vec n) :
    dot a (xorVec x y) = xor (dot a x) (dot a y) := by
  rw [dot_comm, dot_xor_left, dot_comm x a, dot_comm y a]

theorem dot_basisVec : {n : Nat} → (a : Vec n) → (p : Fin n) →
    dot a (basisVec p) = a p
  | 0, _, p => Fin.elim0 p
  | m + 1, a, ⟨0, hk⟩ => by
    have h0 : basisVec ⟨0, hk⟩ ⟨0, Nat.zero_lt_succ m⟩ = true := by simp [basisVec]
    have ht : tailVec (basisVec ⟨0, hk⟩) = (zeroVec : Vec m) := by
      funext ⟨j, hj⟩
      have hne : (⟨j + 1, Nat.succ_lt_succ hj⟩ : Fin (m + 1)) ≠ ⟨0, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [tailVec, basisVec, zeroVec, hne, decide_false]
    unfold dot
    rw [h0, ht, dot_zero_right, Bool.and_true, Bool.xor_false]
  | m + 1, a, ⟨k + 1, hk⟩ => by
    have h0 : basisVec ⟨k + 1, hk⟩ ⟨0, Nat.zero_lt_succ m⟩ = false := by
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨k + 1, hk⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [basisVec, hne, decide_false]
    have ht : tailVec (basisVec ⟨k + 1, hk⟩) = basisVec ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
      funext ⟨j, hj⟩; simp [tailVec, basisVec, Fin.ext_iff]
    unfold dot
    rw [h0, ht, Bool.and_false, Bool.false_xor]
    exact dot_basisVec (tailVec a) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem sign_xor (b c : Bool) : sign (xor b c) = sign b * sign c := by
  cases b <;> cases c <;> rfl

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> rfl

theorem sumVecs_congr : {n : Nat} → {f g : Vec n → Int} →
    (∀ x, f x = g x) → sumVecs f = sumVecs g
  | 0, _, _, h => h _
  | _ + 1, _, _, h => by
    simp only [sumVecs]
    rw [sumVecs_congr (fun v => h (consVec false v)),
        sumVecs_congr (fun v => h (consVec true v))]

theorem sumVecs_add : {n : Nat} → (f g : Vec n → Int) →
    sumVecs (fun x => f x + g x) = sumVecs f + sumVecs g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumVecs, sumVecs_add]
    omega

theorem sumVecs_sub : {n : Nat} → (f g : Vec n → Int) →
    sumVecs (fun x => f x - g x) = sumVecs f - sumVecs g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [sumVecs, sumVecs_sub]
    omega

theorem sumVecs_mul_left : {n : Nat} → (c : Int) → (f : Vec n → Int) →
    sumVecs (fun x => c * f x) = c * sumVecs f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    simp only [sumVecs, sumVecs_mul_left, Int.mul_add]

theorem sumVecs_const : {n : Nat} → (c : Int) →
    sumVecs (n := n) (fun _ => c) = (2 : Int) ^ n * c
  | 0, c => by simp [sumVecs]
  | n + 1, c => by
    simp only [sumVecs, sumVecs_const, Int.pow_succ]
    rw [Int.mul_comm ((2 : Int) ^ n) 2, Int.mul_assoc]
    omega

theorem sumVecs_mono : {n : Nat} → {f g : Vec n → Int} →
    (∀ x, f x ≤ g x) → sumVecs f ≤ sumVecs g
  | 0, _, _, h => h _
  | _ + 1, _, _, h =>
    Int.add_le_add (sumVecs_mono (fun v => h (consVec false v)))
                   (sumVecs_mono (fun v => h (consVec true v)))

theorem sumVecs_delta_zero : {n : Nat} → (c : Int) →
    sumVecs (n := n) (fun a => if isZeroVec a then c else 0) = c
  | 0, c => by simp [sumVecs, isZeroVec]
  | n + 1, c => by
    simp only [sumVecs]
    have s1 : sumVecs (fun v : Vec n => if isZeroVec (consVec false v) then c else 0) =
        sumVecs (fun v : Vec n => if isZeroVec v then c else 0) :=
      sumVecs_congr (fun v => rfl)
    have s2 : sumVecs (fun v : Vec n => if isZeroVec (consVec true v) then c else 0) =
        sumVecs (n := n) (fun _ => (0 : Int)) :=
      sumVecs_congr (fun v => rfl)
    rw [s1, s2, sumVecs_delta_zero c, sumVecs_const]
    simp

theorem sumVecs_xor_shift : {n : Nat} → (d : Vec n) → (f : Vec n → Int) →
    sumVecs (fun x => f (xorVec x d)) = sumVecs f
  | 0, _, f => by
    simp only [sumVecs]
    congr 1; funext i; exact Fin.elim0 i
  | _ + 1, d, f => by
    simp only [sumVecs]
    have hcons : ∀ b (v : Vec _),
        xorVec (consVec b v) d =
          consVec (xor b (d ⟨0, Nat.zero_lt_succ _⟩)) (xorVec v (tailVec d)) := by
      intro b v
      conv => lhs; rw [← consVec_eta d, xorVec_cons]
    cases hd : d ⟨0, Nat.zero_lt_succ _⟩
    · simp only [hcons, hd, Bool.xor_false]
      rw [sumVecs_xor_shift (tailVec d) (fun v => f (consVec false v)),
          sumVecs_xor_shift (tailVec d) (fun v => f (consVec true v))]
    · have hf : ∀ v, f (xorVec (consVec false v) d) = f (consVec true (xorVec v (tailVec d))) := by
        intro v; rw [hcons, hd]; rfl
      have ht : ∀ v, f (xorVec (consVec true v) d) = f (consVec false (xorVec v (tailVec d))) := by
        intro v; rw [hcons, hd]; rfl
      rw [sumVecs_congr hf, sumVecs_congr ht,
          sumVecs_xor_shift (tailVec d) (fun v => f (consVec true v)),
          sumVecs_xor_shift (tailVec d) (fun v => f (consVec false v)),
          Int.add_comm]

/-! ### Walsh Transform: Parseval, Balance, Nonlinearity -/

theorem walsh_cons {n : Nat} (g : Vec (n + 1) → Int) (b : Bool) (a : Vec n) :
    walsh g (consVec b a) =
      walsh (fun v => g (consVec false v)) a +
      sign b * walsh (fun v => g (consVec true v)) a := by
  simp only [walsh, sumVecs]
  congr 1
  · apply sumVecs_congr; intro v
    rw [dot_cons]; simp [Bool.and_false, Bool.false_xor]
  · rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro v
    rw [dot_cons, Bool.and_true, sign_xor]
    simp only [Int.mul_assoc, Int.mul_left_comm]

/-- Parseval's identity for arbitrary integer tables on `F_2^n`. -/
theorem walsh_parseval : {n : Nat} → (g : Vec n → Int) →
    sumVecs (fun a => walsh g a * walsh g a) = (2 : Int) ^ n * sumVecs (fun x => g x * g x)
  | 0, g => by simp [sumVecs, walsh, dot, sign]
  | n + 1, g => by
    let g0 : Vec n → Int := fun v => g (consVec false v)
    let g1 : Vec n → Int := fun v => g (consVec true v)
    have hstep : ∀ a : Vec n,
        walsh g (consVec false a) * walsh g (consVec false a) +
        walsh g (consVec true a) * walsh g (consVec true a) =
        2 * (walsh g0 a * walsh g0 a + walsh g1 a * walsh g1 a) := by
      intro a
      rw [walsh_cons g false a, walsh_cons g true a]
      simp only [sign, Bool.false_eq_true, ↓reduceIte, Int.one_mul, Int.neg_mul]
      let u := walsh g0 a
      let v := walsh g1 a
      change (u + v) * (u + v) + (u + -v) * (u + -v) = 2 * (u * u + v * v)
      simp only [Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    calc
      sumVecs (fun a => walsh g a * walsh g a)
          = sumVecs (fun a => walsh g (consVec false a) * walsh g (consVec false a) +
                              walsh g (consVec true a) * walsh g (consVec true a)) := by
            simp only [sumVecs, sumVecs_add]
      _ = sumVecs (fun a => 2 * (walsh g0 a * walsh g0 a + walsh g1 a * walsh g1 a)) :=
            sumVecs_congr hstep
      _ = 2 * (sumVecs (fun a => walsh g0 a * walsh g0 a) +
               sumVecs (fun a => walsh g1 a * walsh g1 a)) := by
            rw [sumVecs_mul_left, sumVecs_add]
      _ = 2 * ((2 : Int) ^ n * sumVecs (fun x => g0 x * g0 x) +
               (2 : Int) ^ n * sumVecs (fun x => g1 x * g1 x)) := by
            rw [walsh_parseval g0, walsh_parseval g1]
      _ = (2 : Int) ^ (n + 1) * sumVecs (fun x => g x * g x) := by
            rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ n) 2, Int.mul_assoc, ← Int.mul_add]
            rfl

/-- Parseval's identity for Boolean functions: `∑_a W_F(a)^2 = 2^(2n)`. -/
theorem walshBool_parseval {n : Nat} (F : Vec n → Bool) :
    sumVecs (fun a => walshBool F a * walshBool F a) = (2 : Int) ^ (2 * n) := by
  unfold walshBool
  rw [walsh_parseval]
  have h1 : ∀ x : Vec n, sign (F x) * sign (F x) = 1 := fun x => sign_sq (F x)
  rw [sumVecs_congr h1, sumVecs_const, Int.mul_one, ← int_pow_add]
  have : n + n = 2 * n := by omega
  rw [this]

/-- `W_F(0) = 0` when `F` is balanced. -/
theorem walshBool_zero_of_balanced {n : Nat} (F : Vec n → Bool) (hbal : isBalanced n F) :
    walshBool F zeroVec = 0 := by
  unfold walshBool walsh
  have h1 : ∀ x : Vec n, sign (F x) * sign (dot zeroVec x) =
      1 - 2 * (if F x then 1 else 0) := by
    intro x; rw [dot_zero_left]; cases F x <;> rfl
  rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]
  unfold isBalanced hammingWeight at hbal
  omega

theorem walshBool_eq_dist_false {n : Nat} (F : Vec n → Bool) (a : Vec n) :
    walshBool F a = (2 : Int) ^ n - 2 * hammingDist F (affine a false) := by
  unfold walshBool walsh hammingDist affine
  have h1 : ∀ x : Vec n, sign (F x) * sign (dot a x) =
      1 - 2 * (if F x != xor (dot a x) false then 1 else 0) := by
    intro x; cases F x <;> cases dot a x <;> rfl
  rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]

theorem walshBool_eq_dist_true {n : Nat} (F : Vec n → Bool) (a : Vec n) :
    -walshBool F a = (2 : Int) ^ n - 2 * hammingDist F (affine a true) := by
  unfold walshBool walsh hammingDist affine
  have h1 : ∀ x : Vec n, -(sign (F x) * sign (dot a x)) =
      1 - 2 * (if F x != xor (dot a x) true then 1 else 0) := by
    intro x; cases F x <;> cases dot a x <;> rfl
  have hneg : -sumVecs (fun x => sign (F x) * sign (dot a x)) =
      sumVecs (fun x => -(sign (F x) * sign (dot a x))) := by
    have := sumVecs_mul_left (-1) (fun x => sign (F x) * sign (dot a x))
    simp only [Int.neg_mul, Int.one_mul] at this
    exact this.symm
  rw [hneg, sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]

/-- Nonlinearity `≥ d` implies `|W_F(a)| ≤ 2^n - 2d` for all `a`. -/
theorem abs_walshBool_le_of_nl {n : Nat} (F : Vec n → Bool) (d B : Int)
    (hnl : hasNonlinearityAtLeast n F d) (hB : (2 : Int) ^ n - 2 * d ≤ B) :
    ∀ a : Vec n, -B ≤ walshBool F a ∧ walshBool F a ≤ B := by
  intro a
  have h0 := hnl a false
  have h1 := hnl a true
  have e0 := walshBool_eq_dist_false F a
  have e1 := walshBool_eq_dist_true F a
  omega

/-- Constant-one Walsh transform: `2^n` at `0` and `0` elsewhere, so always divisible by `2^n`. -/
theorem walsh_const_one_dvd {n : Nat} (a : Vec n) :
    (2 : Int) ^ n ∣ walsh (fun _ => (1 : Int)) a := by
  by_cases ha : a = zeroVec
  · subst ha
    have h1 : ∀ x : Vec n, (1 : Int) * sign (dot zeroVec x) = 1 := by
      intro x; rw [dot_zero_left]; rfl
    unfold walsh; rw [sumVecs_congr h1, sumVecs_const]; exact ⟨1, by omega⟩
  · have hex : ∃ p : Fin n, a p = true := by
      apply Classical.byContradiction; intro h; apply ha; funext i
      cases hai : a i with
      | false => rfl
      | true => exact False.elim (h ⟨i, hai⟩)
    obtain ⟨p, hp⟩ := hex
    have hbp : dot a (basisVec p) = true := by rw [dot_basisVec, hp]
    have hshift := sumVecs_xor_shift (basisVec p) (fun x => sign (dot a x))
    have hflip : ∀ x : Vec n, sign (dot a (xorVec x (basisVec p))) = -sign (dot a x) := by
      intro x; rw [dot_xor_right, hbp, sign_xor]; cases dot a x <;> rfl
    have hneg : sumVecs (fun x => -sign (dot a x)) = -sumVecs (fun x => sign (dot a x)) := by
      have := sumVecs_mul_left (-1) (fun x => sign (dot a x))
      simp only [Int.neg_mul, Int.one_mul] at this; exact this
    have hz : walsh (fun _ => (1 : Int)) a = 0 := by
      have hw : walsh (fun _ => (1 : Int)) a = sumVecs (fun x => sign (dot a x)) :=
        sumVecs_congr (fun x => Int.one_mul _)
      rw [hw]
      rw [sumVecs_congr hflip, hneg] at hshift
      omega
    rw [hz]; exact ⟨0, by simp⟩

/-- Parity relation: for `n ≥ 2`, `4 ∣ W_F(a)` iff `2 ∣ hammingWeight F`. -/
theorem walshBool_dvd_four_iff_even_wt {n : Nat} (hn : 2 ≤ n)
    (F : Vec n → Bool) (a : Vec n) :
    ((4 : Int) ∣ walshBool F a) ↔ ((2 : Int) ∣ hammingWeight F) := by
  have h2n4 : (4 : Int) ∣ (2 : Int) ^ n := two_pow_dvd_of_le hn
  have hwtA : (2 : Int) ∣ sumVecs (fun x => if dot a x then (1 : Int) else 0) := by
    obtain ⟨u, hu⟩ := walsh_const_one_dvd a
    have hrel : walsh (fun _ => (1 : Int)) a =
        (2 : Int) ^ n - 2 * sumVecs (fun x => if dot a x then (1 : Int) else 0) := by
      unfold walsh
      have h1 : ∀ x : Vec n, (1 : Int) * sign (dot a x) =
          1 - 2 * (if dot a x then 1 else 0) := by intro x; cases dot a x <;> rfl
      rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one]
    obtain ⟨t, ht⟩ := h2n4
    have hpow4 : (2 : Int) ^ n * u = 4 * (t * u) := by
      rw [ht, Int.mul_assoc]
    rw [hu, hpow4, ht] at hrel
    exact ⟨t - t * u, by omega⟩
  have hpw : ∀ x : Vec n,
      (if F x != affine a false x then (1 : Int) else 0) =
      (if F x then 1 else 0) + (if dot a x then 1 else 0) -
      2 * (if F x && dot a x then 1 else 0) := by
    intro x; unfold affine; cases F x <;> cases dot a x <;> rfl
  have hdist : hammingDist F (affine a false) =
      hammingWeight F + sumVecs (fun x => if dot a x then (1 : Int) else 0) -
      2 * sumVecs (fun x => if F x && dot a x then (1 : Int) else 0) := by
    unfold hammingDist hammingWeight
    rw [sumVecs_congr hpw, sumVecs_sub, sumVecs_add, sumVecs_mul_left]
  rw [walshBool_eq_dist_false, hdist]
  obtain ⟨t4, ht4⟩ := h2n4
  obtain ⟨tA, htA⟩ := hwtA
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨t4 - q - tA + sumVecs (fun x => if F x && dot a x then (1 : Int) else 0), by omega⟩
  · rintro ⟨tF, htF⟩
    exact ⟨t4 - tF - tA + sumVecs (fun x => if F x && dot a x then (1 : Int) else 0), by omega⟩

/-- Every Walsh coefficient of a balanced function on `n ≥ 2` variables is divisible by 4. -/
theorem walshBool_dvd_four_of_balanced {n : Nat} (hn : 2 ≤ n) (F : Vec n → Bool)
    (hbal : isBalanced n F) (a : Vec n) : (4 : Int) ∣ walshBool F a := by
  rw [walshBool_dvd_four_iff_even_wt hn F a]
  have h2n4 : (4 : Int) ∣ (2 : Int) ^ n := by
    have : n = 2 + (n - 2) := by omega
    rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (n - 2), rfl⟩
  obtain ⟨t, ht⟩ := h2n4
  unfold isBalanced at hbal
  exact ⟨t, by omega⟩

/-! ## Section 2: Discrete Differences & Universal Reed–Muller Minimum Distance -/

/-- First discrete difference along `d`. -/
def diff {n : Nat} (d : Vec n) (g : Vec n → Int) (a : Vec n) : Int :=
  g a - g (xorVec a d)

/-- Iterated discrete difference along a list of directions `ds`. -/
def diffs {n : Nat} : List (Vec n) → (Vec n → Int) → Vec n → Int
  | [], g, a => g a
  | d :: ds, g, a => diffs ds (diff d g) a

theorem diffs_congr {n : Nat} : (ds : List (Vec n)) → {f g : Vec n → Int} →
    (∀ a, f a = g a) → ∀ a, diffs ds f a = diffs ds g a
  | [], _, _, h, a => h a
  | d :: ds, _, _, h, a =>
    diffs_congr ds (fun x => by simp only [diff, h]) a

theorem diffs_sub {n : Nat} : (ds : List (Vec n)) → (f g : Vec n → Int) →
    ∀ a, diffs ds (fun x => f x - g x) a = diffs ds f a - diffs ds g a
  | [], _, _, _ => rfl
  | d :: ds, f, g, a => by
    have h1 : ∀ x, diff d (fun y => f y - g y) x = diff d f x - diff d g x := by
      intro x; simp only [diff]; omega
    rw [diffs, diffs_congr ds h1 a, diffs_sub ds (diff d f) (diff d g) a]; rfl

theorem diffs_mul_left {n : Nat} : (ds : List (Vec n)) → (c : Int) → (f : Vec n → Int) →
    ∀ a, diffs ds (fun x => c * f x) a = c * diffs ds f a
  | [], _, _, _ => rfl
  | d :: ds, c, f, a => by
    have h1 : ∀ x, diff d (fun y => c * f y) x = c * diff d f x := by
      intro x; simp only [diff, Int.mul_sub]
    rw [diffs, diffs_congr ds h1 a, diffs_mul_left ds c (diff d f) a]; rfl

theorem diffs_const {n : Nat} (ds : List (Vec n)) (hne : ds ≠ []) (c : Int) (a : Vec n) :
    diffs ds (fun _ => c) a = 0 := by
  have hz : ∀ (es : List (Vec n)) (x : Vec n), diffs es (fun _ => (0 : Int)) x = 0 := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons _ _ ih => intro x; exact diffs_congr _ (fun _ => Int.sub_self 0) x ▸ ih x
  cases ds with
  | nil => exact False.elim (hne rfl)
  | cons d ds' =>
    have h0 : ∀ x, diff d (fun _ => c) x = 0 := fun _ => Int.sub_self c
    rw [diffs, diffs_congr ds' h0 a, hz]

theorem diffs_dvd_of_pointwise_dvd {n : Nat} : (ds : List (Vec n)) → {m : Int} →
    {f : Vec n → Int} → (∀ a, m ∣ f a) → ∀ a, m ∣ diffs ds f a
  | [], _, _, h, a => h a
  | d :: ds, _, _, h, a =>
    diffs_dvd_of_pointwise_dvd ds (fun x => Int.dvd_sub (h x) (h (xorVec x d))) a

theorem diff_walsh {n : Nat} (d : Vec n) (v : Vec n → Int) (a : Vec n) :
    diff d (walsh v) a = 2 * walsh (fun x => if dot d x then v x else 0) a := by
  unfold diff walsh
  rw [← sumVecs_sub, ← sumVecs_mul_left]
  apply sumVecs_congr; intro x
  dsimp only
  rw [dot_xor_left]
  have hneg1 : ∀ z : Int, z * (-1) = -z := fun z => by omega
  cases dot d x <;> cases dot a x
  · change v x * 1 - v x * 1 = 2 * (0 * 1); omega
  · change v x * (-1) - v x * (-1) = 2 * (0 * (-1)); omega
  · change v x * 1 - v x * (-1) = 2 * (v x * 1); rw [hneg1]; omega
  · change v x * (-1) - v x * 1 = 2 * (v x * (-1)); rw [hneg1]; omega

/-- The `k`-th discrete difference of ANY integer Walsh transform is divisible by `2^k`. -/
theorem diffs_walsh_dvd {n : Nat} : (ds : List (Vec n)) → (v : Vec n → Int) →
    ∀ a, (2 : Int) ^ ds.length ∣ diffs ds (walsh v) a
  | [], v, a => ⟨walsh v a, by simp [diffs]⟩
  | d :: ds, v, a => by
    simp only [diffs, List.length_cons, Int.pow_succ]
    rw [diffs_congr ds (diff_walsh d v) a, diffs_mul_left]
    obtain ⟨z, hz⟩ := diffs_walsh_dvd ds (fun x => if dot d x then v x else 0) a
    rw [hz]
    exact ⟨z, by rw [Int.mul_comm ((2 : Int) ^ ds.length) 2, Int.mul_assoc]⟩

/-- Universal Boolean difference divisibility: for ANY `F : F_2^n → Bool` (balanced or not!)
    and ANY list `ds` with `ds.length + 1 ≤ n`, `2^(ds.length + 1) ∣ diffs ds (walshBool F) a`. -/
theorem diffs_walshBool_dvd {n : Nat} (F : Vec n → Bool) (ds : List (Vec n))
    (hlen : ds.length + 1 ≤ n) (a : Vec n) :
    (2 : Int) ^ (ds.length + 1) ∣ diffs ds (walshBool F) a := by
  have hsplit : ∀ b : Vec n, walshBool F b =
      walsh (fun _ => (1 : Int)) b - 2 * walsh (fun x => if F x then 1 else 0) b := by
    intro b
    unfold walshBool walsh
    rw [← sumVecs_mul_left, ← sumVecs_sub]
    apply sumVecs_congr; intro x
    dsimp only
    cases F x <;> cases dot b x <;> rfl
  rw [diffs_congr ds hsplit a, diffs_sub, diffs_mul_left]
  have hdvd1 : (2 : Int) ^ (ds.length + 1) ∣ diffs ds (walsh (fun _ => (1 : Int))) a := by
    apply diffs_dvd_of_pointwise_dvd ds
    intro b
    obtain ⟨t, ht⟩ := walsh_const_one_dvd b
    have hpow : (2 : Int) ^ (ds.length + 1) ∣ (2 : Int) ^ n := by
      have hn' : n = (ds.length + 1) + (n - (ds.length + 1)) := by omega
      conv => rhs; rw [hn', int_pow_add]
      exact ⟨(2 : Int) ^ (n - (ds.length + 1)), rfl⟩
    obtain ⟨u, hu⟩ := hpow
    exact ⟨u * t, by rw [ht, hu, Int.mul_assoc]⟩
  have hdvd2 : (2 : Int) ^ (ds.length + 1) ∣
      2 * diffs ds (walsh (fun x => if F x then 1 else 0)) a := by
    obtain ⟨z, hz⟩ := diffs_walsh_dvd ds (fun x => if F x then 1 else 0) a
    rw [hz, Int.pow_succ]
    exact ⟨z, by rw [Int.mul_comm ((2 : Int) ^ ds.length) 2, Int.mul_assoc]⟩
  exact Int.dvd_sub hdvd1 hdvd2

/-! ### Universal Reed–Muller Minimum Distance (`rm_min_distance`) -/

theorem diffs_lift_cons {n : Nat} : (ds : List (Vec n)) → (b : Bool) →
    (g : Vec (n + 1) → Int) → ∀ v : Vec n,
    diffs (ds.map (consVec false)) g (consVec b v) =
      diffs ds (fun x => g (consVec b x)) v
  | [], _, _, _ => rfl
  | d :: ds, b, g, v => by
    simp only [List.map_cons, diffs]
    rw [diffs_lift_cons ds b (diff (consVec false d) g) v]
    apply diffs_congr ds
    intro x
    simp only [diff, xorVec_cons, Bool.xor_false]

/-- Universal Reed–Muller minimum distance over `ℤ/2ℤ`:
    any function `g : F_2^n → ℤ` whose `(r + 1)`-st discrete differences are all even
    and which takes at least one odd value must take at least `2^n / 2^r` odd values. -/
theorem rm_min_distance : {n : Nat} → (r : Nat) → (g : Vec n → Int) →
    (∀ ds : List (Vec n), ds.length = r + 1 → ∀ a, diffs ds g a % 2 = 0) →
    (∃ b : Vec n, g b % 2 = 1) →
    (2 : Int) ^ n ≤ (2 : Int) ^ r * oddCount g
  | 0, r, g, _, ⟨b, hb⟩ => by
    have h0 : b = (fun i : Fin 0 => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    subst h0
    have hoc : oddCount g = 1 := by simp [oddCount, sumVecs, hb]
    rw [hoc, Int.mul_one]
    have hp := two_pow_pos r
    change 1 ≤ (2 : Int) ^ r; omega
  | n + 1, 0, g, hdeg, ⟨b, hb⟩ => by
    have hall : ∀ a : Vec (n + 1), g a % 2 = 1 := by
      intro a
      have hd := hdeg [xorVec a b] rfl a
      simp only [diffs, diff] at hd
      have hxb : xorVec a (xorVec a b) = b := by
        rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]
      rw [hxb] at hd
      omega
    have hoc : oddCount g = (2 : Int) ^ (n + 1) := by
      unfold oddCount
      have h1 : ∀ a : Vec (n + 1), (if g a % 2 = 1 then (1 : Int) else 0) = 1 :=
        fun a => by simp [hall a]
      rw [sumVecs_congr h1, sumVecs_const, Int.mul_one]
    rw [hoc, Int.pow_zero, Int.one_mul]
    exact Int.le_refl _
  | n + 1, r + 1, g, hdeg, ⟨b, hb⟩ => by
    let g0 : Vec n → Int := fun v => g (consVec false v)
    let g1 : Vec n → Int := fun v => g (consVec true v)
    let h  : Vec n → Int := fun v => g0 v - g1 v
    have hsplit_oc : oddCount g = oddCount g0 + oddCount g1 := rfl
    have hdeg0 : ∀ ds : List (Vec n), ds.length = r + 2 → ∀ v, diffs ds g0 v % 2 = 0 := by
      intro ds hlen v
      have := hdeg (ds.map (consVec false)) (by simp [hlen]) (consVec false v)
      rwa [diffs_lift_cons] at this
    have hdeg1 : ∀ ds : List (Vec n), ds.length = r + 2 → ∀ v, diffs ds g1 v % 2 = 0 := by
      intro ds hlen v
      have := hdeg (ds.map (consVec false)) (by simp [hlen]) (consVec true v)
      rwa [diffs_lift_cons] at this
    have hdegh : ∀ ds : List (Vec n), ds.length = r + 1 → ∀ v, diffs ds h v % 2 = 0 := by
      intro ds hlen v
      let e0 : Vec (n + 1) := consVec true zeroVec
      have := hdeg (e0 :: ds.map (consVec false)) (by simp [hlen]) (consVec false v)
      simp only [diffs] at this
      rw [diffs_lift_cons] at this
      have heq : ∀ x : Vec n, diff e0 g (consVec false x) = h x := by
        intro x
        simp only [diff, e0, xorVec_cons, Bool.false_xor, xorVec_zero_right, h, g0, g1]
      rwa [diffs_congr ds heq v] at this
    by_cases hlive : ∃ v : Vec n, h v % 2 = 1
    · have ih := rm_min_distance r h hdegh hlive
      have hle : oddCount h ≤ oddCount g0 + oddCount g1 := by
        unfold oddCount
        rw [← sumVecs_add]
        apply sumVecs_mono; intro v
        dsimp only [h]
        by_cases h0 : g0 v % 2 = 1 <;> by_cases h1 : g1 v % 2 = 1 <;> simp [h0, h1] <;> omega
      have hpos := two_pow_pos r
      have hmul : (2 : Int) ^ r * oddCount h ≤ (2 : Int) ^ r * (oddCount g0 + oddCount g1) :=
        Int.mul_le_mul_of_nonneg_left hle (by omega)
      rw [hsplit_oc, Int.pow_succ, Int.pow_succ,
          Int.mul_comm ((2 : Int) ^ r) 2, Int.mul_assoc]
      omega
    · have heven : ∀ v : Vec n, g0 v % 2 = g1 v % 2 := by
        intro v
        have hnot : h v % 2 ≠ 1 := fun hv => hlive ⟨v, hv⟩
        dsimp only [h] at hnot; omega
      have hlive0 : ∃ v : Vec n, g0 v % 2 = 1 := by
        refine ⟨tailVec b, ?_⟩
        have hb' := hb; rw [← consVec_eta b] at hb'
        cases hb0 : b ⟨0, Nat.zero_lt_succ n⟩
        · rw [hb0] at hb'; exact hb'
        · rw [hb0] at hb'; have := heven (tailVec b); dsimp only [g0, g1] at *; omega
      have hlive1 : ∃ v : Vec n, g1 v % 2 = 1 := by
        obtain ⟨v, hv⟩ := hlive0
        exact ⟨v, by rw [← heven v]; exact hv⟩
      have ih0 := rm_min_distance (r + 1) g0 hdeg0 hlive0
      have ih1 := rm_min_distance (r + 1) g1 hdeg1 hlive1
      rw [hsplit_oc, Int.pow_succ, Int.mul_add]
      omega

/-! ## Section 3: Unconstrained 2-Adic Rigidity & Balanced Tier-A Cascade -/

theorem abs_le_sub_of_mod {z B m : Int} (hm : 0 < m)
    (hlo : -B ≤ z) (hhi : z ≤ B) (hdB : (2 * m) ∣ B) (hdz : m ∣ z) (hnd : ¬ (2 * m) ∣ z) :
    -(B - m) ≤ z ∧ z ≤ B - m := by
  obtain ⟨q, hq⟩ := hdB
  obtain ⟨r, hr⟩ := hdz
  have hB : B = m * (2 * q) := by rw [hq, Int.mul_comm 2 m, Int.mul_assoc]
  have hne : r ≠ 2 * q ∧ r ≠ -(2 * q) := by
    constructor <;> intro heq <;> apply hnd
    · exact ⟨q, by rw [hr, heq, Int.mul_comm 2 m, Int.mul_assoc]⟩
    · exact ⟨-q, by rw [hr, heq, Int.mul_neg, Int.mul_neg, Int.mul_comm 2 m, Int.mul_assoc]⟩
  have hrle : r ≤ 2 * q :=
    Int.le_of_mul_le_mul_left (by rw [← hr, ← hB]; exact hhi) hm
  have hrge : -(2 * q) ≤ r :=
    Int.le_of_mul_le_mul_left (by rw [Int.mul_neg, ← hB, ← hr]; exact hlo) hm
  have h1 : r ≤ 2 * q - 1 := by omega
  have h2 : -(2 * q - 1) ≤ r := by omega
  have m1 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ m)
  have m2 := Int.mul_le_mul_of_nonneg_left h2 (by omega : 0 ≤ m)
  rw [← hr, Int.mul_sub, Int.mul_one, ← hB] at m1
  rw [← hr, Int.mul_neg, Int.mul_sub, Int.mul_one, ← hB] at m2
  omega

theorem abs_le_sub_of_even_mod {z B m : Int} (hm : 0 < m)
    (hlo : -B ≤ z) (hhi : z ≤ B) (hBodd : ∃ q : Int, B = m * (2 * q + 1))
    (hd2z : (2 * m) ∣ z) :
    -(B - m) ≤ z ∧ z ≤ B - m := by
  obtain ⟨q, hq⟩ := hBodd
  obtain ⟨r, hr⟩ := hd2z
  have hz : z = m * (2 * r) := by rw [hr, Int.mul_comm 2 m, Int.mul_assoc]
  have h1 : 2 * r ≤ 2 * q + 1 :=
    Int.le_of_mul_le_mul_left (by rw [← hz, ← hq]; exact hhi) hm
  have h2 : -(2 * q + 1) ≤ 2 * r :=
    Int.le_of_mul_le_mul_left (by rw [Int.mul_neg, ← hq, ← hz]; exact hlo) hm
  have hr1 : 2 * r ≤ 2 * q := by omega
  have hr2 : -(2 * q) ≤ 2 * r := by omega
  have m1 := Int.mul_le_mul_of_nonneg_left hr1 (by omega : 0 ≤ m)
  have m2 := Int.mul_le_mul_of_nonneg_left hr2 (by omega : 0 ≤ m)
  have hBm : B - m = m * (2 * q) := by rw [hq, Int.mul_add, Int.mul_one]; omega
  rw [← hz, ← hBm] at m1
  rw [Int.mul_neg, ← hz, ← hBm] at m2
  omega

theorem walshBool_quotient_deg {n j : Nat} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (F : Vec n → Bool) (hdiv : ∀ a, (2 : Int) ^ j ∣ walshBool F a) (c : Int) :
    ∀ ds : List (Vec n), ds.length = j → ∀ a,
      diffs ds (fun b => walshBool F b / (2 : Int) ^ j + c) a % 2 = 0 := by
  intro ds hlen a
  let m : Int := (2 : Int) ^ j
  have hm : 0 < m := two_pow_pos j
  have hne : ds ≠ [] := by intro h; simp [h] at hlen; omega
  have hrepr : ∀ b, m * (walshBool F b / m + c) = walshBool F b + m * c := by
    intro b
    obtain ⟨t, ht⟩ := hdiv b
    have hdiv_eq : walshBool F b / m = t := by
      rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
    rw [hdiv_eq, Int.mul_add, ht]
  have e := diffs_mul_left ds m (fun b => walshBool F b / m + c) a
  have hadd : ∀ b, walshBool F b + m * c = walshBool F b - (-(m * c)) := fun b => by omega
  rw [diffs_congr ds hrepr a, diffs_congr ds hadd a, diffs_sub,
      diffs_const ds hne (-(m * c)) a, Int.sub_zero] at e
  obtain ⟨z, hz⟩ := diffs_walshBool_dvd F ds (by omega) a
  rw [hlen, Int.pow_succ] at hz
  have hz' : m * diffs ds (fun b => walshBool F b / m + c) a = m * (2 * z) := by
    rw [← e, hz]; dsimp only [m]; rw [Int.mul_assoc]
  have heq := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hm) hz'
  rw [heq]; omega

/-- Energy identity: `(2^n) * B^2 - (B^2 - (B - 2^r)^2) * 2^(n - (r - 1)) = 2^n * B^2 - 4 * 2^n * B + 2^(n + r + 1)`. -/
theorem energy_deficit_identity {n r : Nat} (hr1 : 1 ≤ r) (hrn : r ≤ n) (B : Int) :
    (2 : Int) ^ n * (B * B) -
      (B * B - (B - (2 : Int) ^ r) * (B - (2 : Int) ^ r)) * (2 : Int) ^ (n - (r - 1)) =
    (2 : Int) ^ n * (B * B) - 4 * ((2 : Int) ^ n * B) + (2 : Int) ^ (n + r + 1) := by
  have hprod1 : (2 : Int) ^ (n - (r - 1)) * (2 : Int) ^ r = 2 * (2 : Int) ^ n := by
    rw [← int_pow_add]; have : n - (r - 1) + r = n + 1 := by omega
    rw [this, Int.pow_succ, Int.mul_comm]
  have hprod2 : (2 : Int) ^ (n - (r - 1)) * ((2 : Int) ^ r * (2 : Int) ^ r) =
      (2 : Int) ^ (n + r + 1) := by
    rw [← int_pow_add, ← int_pow_add]; congr 1; omega
  have hexp : B * B - (B - (2 : Int) ^ r) * (B - (2 : Int) ^ r) =
      2 * (B * (2 : Int) ^ r) - (2 : Int) ^ r * (2 : Int) ^ r := by
    rw [sq_sub_expand]; omega
  rw [hexp, Int.sub_mul]
  have ht1 : 2 * (B * (2 : Int) ^ r) * (2 : Int) ^ (n - (r - 1)) = 4 * ((2 : Int) ^ n * B) := by
    calc 2 * (B * (2 : Int) ^ r) * (2 : Int) ^ (n - (r - 1))
        = 2 * (B * ((2 : Int) ^ (n - (r - 1)) * (2 : Int) ^ r)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ r)]
      _ = 2 * (B * (2 * (2 : Int) ^ n)) := by rw [hprod1]
      _ = 2 * (2 * ((2 : Int) ^ n * B)) := by
          congr 1; rw [Int.mul_comm B, Int.mul_assoc, Int.mul_comm ((2 : Int) ^ n) B]
      _ = 4 * ((2 : Int) ^ n * B) := by omega
  have ht2 : (2 : Int) ^ r * (2 : Int) ^ r * (2 : Int) ^ (n - (r - 1)) =
      (2 : Int) ^ (n + r + 1) := by
    rw [Int.mul_comm _ ((2 : Int) ^ (n - (r - 1)))]; exact hprod2
  rw [ht1, ht2]; omega

/-- Single unconstrained 2-adic step: if `2^j ∣ W_F`, `2^(j+1) ∣ B`, and the single
    RM energy inequality holds, then `2^(j+1) ∣ W_F` everywhere! -/
theorem unconstrained_2adic_step {n j : Nat} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (F : Vec n → Bool) (B : Int) (hBm : (2 : Int) ^ j ≤ B)
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hdiv : ∀ a, (2 : Int) ^ j ∣ walshBool F a)
    (hBdiv : (2 : Int) ^ (j + 1) ∣ B)
    (hE : ((2 : Int) ^ n - (2 : Int) ^ (n - (j - 1))) * (B * B) +
          (2 : Int) ^ (n - (j - 1)) * ((B - (2 : Int) ^ j) * (B - (2 : Int) ^ j)) <
          (2 : Int) ^ (2 * n)) :
    ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a := by
  let m : Int := (2 : Int) ^ j
  have hm : 0 < m := two_pow_pos j
  have h2m : (2 : Int) ^ (j + 1) = 2 * m := by rw [Int.pow_succ, Int.mul_comm]
  by_cases hall : ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a
  · exact hall
  · exfalso
    let g : Vec n → Int := fun a => walshBool F a / m + 0
    have hlive : ∃ a, g a % 2 = 1 := by
      apply Classical.byContradiction; intro h; apply hall; intro a
      have hne : g a % 2 ≠ 1 := fun e => h ⟨a, e⟩
      obtain ⟨t, ht⟩ := hdiv a
      have hqt : walshBool F a / m = t := by
        rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
      have ht2 : t % 2 = 0 := by dsimp only [g] at hne; rw [hqt, Int.add_zero] at hne; omega
      rw [h2m, ht]
      exact ⟨t / 2, by rw [Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
    have hdeg : ∀ ds : List (Vec n), ds.length = (j - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
      intro ds hlen a
      exact walshBool_quotient_deg hj1 hjn F hdiv 0 ds (by omega) a
    have hrm := rm_min_distance (j - 1) g hdeg hlive
    have hdm : (2 : Int) ^ (j - 1) * (2 : Int) ^ (n - (j - 1)) = (2 : Int) ^ n := by
      rw [← int_pow_add]; congr 1; omega
    have hoc : (2 : Int) ^ (n - (j - 1)) ≤ oddCount g :=
      Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (j - 1))
    have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
      have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
      omega
    have hpt : ∀ a : Vec n,
        walshBool F a * walshBool F a ≤
        B * B - (B * B - (B - m) * (B - m)) * (if g a % 2 = 1 then 1 else 0) := by
      intro a
      obtain ⟨hlo, hhi⟩ := hcap a
      by_cases hg : g a % 2 = 1
      · simp only [hg, ↓reduceIte, Int.mul_one]
        have hnd : ¬ (2 * m) ∣ walshBool F a := by
          intro h2d; obtain ⟨u, hu⟩ := h2d
          have hqt : walshBool F a / m = 2 * u := by
            have : walshBool F a = m * (2 * u) := by rw [hu, Int.mul_comm 2 m, Int.mul_assoc]
            rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
          dsimp only [g] at hg; rw [hqt, Int.add_zero] at hg; omega
        have hab := abs_le_sub_of_mod hm hlo hhi (h2m ▸ hBdiv) (hdiv a) hnd
        have hsq := sq_le_of_abs_le hab.1 hab.2
        omega
      · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        exact sq_le_of_abs_le hlo hhi
    have hsum := sumVecs_mono hpt
    rw [walshBool_parseval, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
    change (2 : Int) ^ (2 * n) ≤
      (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
    have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
    have hlin := lin_energy_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (j - 1))) (B * B) ((B - m) * (B - m))
    dsimp only [m] at hsum hmul hlin
    omega

theorem tierA_ineq_mono {n j k : Nat} (hj : 1 ≤ j) (hjk : j < k) (hkn : k + 1 ≤ n)
    {B : Int}
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) :
    ((2 : Int) ^ n - (2 : Int) ^ (n - (j - 1))) * (B * B) +
    (2 : Int) ^ (n - (j - 1)) * ((B - (2 : Int) ^ j) * (B - (2 : Int) ^ j)) <
    (2 : Int) ^ (2 * n) := by
  have hrew : ∀ r : Nat, 1 ≤ r → r ≤ n →
      ((2 : Int) ^ n - (2 : Int) ^ (n - (r - 1))) * (B * B) +
      (2 : Int) ^ (n - (r - 1)) * ((B - (2 : Int) ^ r) * (B - (2 : Int) ^ r)) =
      (2 : Int) ^ n * (B * B) - 4 * ((2 : Int) ^ n * B) + (2 : Int) ^ (n + r + 1) := by
    intro r hr1 hrn
    rw [← lin_energy_eq, energy_deficit_identity hr1 hrn B]
  rw [hrew j hj (by omega), hrew k (by omega) (by omega)] at *
  have hpow_lt : (2 : Int) ^ (n + j + 1) < (2 : Int) ^ (n + k + 1) :=
    two_pow_lt_of_lt (by omega)
  omega

/-- **Master Theorem I-A (Unconstrained 2-Adic Rigidity & Zero-Free Spectrum):**
    For ANY `n ≥ 3`, `2 ≤ k ≤ n - 1`, and odd multiple `B = 2^k * (2q + 1)` with
    `(B - 2)^2 < 2^n` and the single top-step energy inequality, EVERY (even unbalanced!)
    Boolean function `F : F_2^n → Bool` with `|W_F| ≤ B` must satisfy
    `W_F(a) ≡ 2^k (mod 2^(k+1))` for ALL `a ∈ F_2^n` (in particular, `W_F(a) ≠ 0` everywhere!). -/
theorem unconstrained_exact_residue {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (F : Vec n → Bool) (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hodd_elim : (B - 2) * (B - 2) < (2 : Int) ^ n)
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) :
    ∀ a : Vec n, walshBool F a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  have hBk : (2 : Int) ^ k ≤ B := by
    rw [hB]; have := two_pow_pos k
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ k)
    omega
  -- Step 0: Force 4 ∣ W_F everywhere (since odd hammingWeight forces W_F ≡ 2 mod 4 => |W_F| ≤ B - 2)
  have hdiv4 : ∀ a : Vec n, (4 : Int) ∣ walshBool F a := by
    have h4B : (4 : Int) ∣ B := by
      rw [hB]; have : k = 2 + (k - 2) := by omega
      rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (k - 2) * (2 * q + 1), by simp [Int.mul_assoc]⟩
    have h2n4 : (4 : Int) ∣ (2 : Int) ^ n := by
      have : n = 2 + (n - 2) := by omega
      rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (n - 2), rfl⟩
    by_cases hwt : (2 : Int) ∣ hammingWeight F
    · intro a; exact (walshBool_dvd_four_iff_even_wt (by omega) F a).mpr hwt
    · exfalso
      have hle : ∀ a : Vec n, walshBool F a * walshBool F a ≤ (B - 2) * (B - 2) := by
        intro a
        have hnd4 : ¬ (4 : Int) ∣ walshBool F a := by
          intro h4a; exact hwt ((walshBool_dvd_four_iff_even_wt (by omega) F a).mp h4a)
        have h2a : (2 : Int) ∣ walshBool F a := by
          rw [walshBool_eq_dist_false]
          obtain ⟨t, ht⟩ := h2n4
          exact ⟨2 * t - hammingDist F (affine a false), by omega⟩
        obtain ⟨hlo, hhi⟩ := hcap a
        have hab := abs_le_sub_of_mod (m := 2) (by decide) hlo hhi h4B h2a hnd4
        exact sq_le_of_abs_le hab.1 hab.2
      have hsum := sumVecs_mono hle
      rw [walshBool_parseval, sumVecs_const] at hsum
      have hmul := Int.mul_lt_mul_of_pos_left hodd_elim (two_pow_pos n)
      have hsq : (2 : Int) ^ n * (2 : Int) ^ n = (2 : Int) ^ (2 * n) := by
        rw [← int_pow_add]; congr 1; omega
      omega
  -- Step 1: Induction on j from 2 up to k, proving 2^j ∣ W_F everywhere!
  have hdiv_all : ∀ j : Nat, 2 ≤ j → j ≤ k → ∀ a : Vec n, (2 : Int) ^ j ∣ walshBool F a := by
    intro j hj2 hjk
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases h2 : j' = 1
      · subst h2; exact hdiv4
      · have hdiv_prev := ih (by omega) (by omega)
        have hBj : (2 : Int) ^ (j' + 1) ∣ B := by
          rw [hB]; exact dvd_mul_right_of_dvd (two_pow_dvd_of_le (by omega))
        have hBm : (2 : Int) ^ j' ≤ B := by
          have : (2 : Int) ^ j' < (2 : Int) ^ k := two_pow_lt_of_lt (by omega)
          omega
        have hEj := tierA_ineq_mono (j := j') (by omega) (by omega) hkn hEk
        exact unconstrained_2adic_step (by omega) (by omega) F B hBm hcap hdiv_prev hBj hEj
  have hdivk := hdiv_all k hk2 (Nat.le_refl k)
  -- Step 2: At j = k, g(a) = W_F(a)/2^k + 1 detects 2^(k+1) ∣ W_F(a).
  let m : Int := (2 : Int) ^ k
  have hm : 0 < m := two_pow_pos k
  have h2m : (2 : Int) ^ (k + 1) = 2 * m := by rw [Int.pow_succ, Int.mul_comm]
  intro a
  apply Classical.byContradiction; intro hneq
  have h2div_a : (2 * m) ∣ walshBool F a := by
    obtain ⟨t, ht⟩ := hdivk a
    rw [h2m] at hneq
    have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have ht0 : t % 2 = 0 := by
      cases hcases with
      | inl h0 => exact h0
      | inr h1 =>
        have ht_odd : t = 2 * (t / 2) + 1 := by omega
        have hwa : walshBool F a = m + (2 * m) * (t / 2) := by
          conv => lhs; rw [ht, ht_odd]
          change m * (2 * (t / 2) + 1) = m + (2 * m) * (t / 2)
          rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm m 2, Int.add_comm]
        have hrem : walshBool F a % (2 * m) = m := by
          rw [hwa, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        exact False.elim (hneq hrem)
    exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
  let g : Vec n → Int := fun b => walshBool F b / m + 1
  have hlive : ∃ b, g b % 2 = 1 := by
    refine ⟨a, ?_⟩
    obtain ⟨u, hu⟩ := h2div_a
    have hqt : walshBool F a / m = 2 * u := by
      have : walshBool F a = m * (2 * u) := by rw [hu, Int.mul_comm 2 m, Int.mul_assoc]
      rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
    dsimp only [g]; rw [hqt]; omega
  have hdeg : ∀ ds : List (Vec n), ds.length = (k - 1) + 1 → ∀ b, diffs ds g b % 2 = 0 := by
    intro ds hlen b
    exact walshBool_quotient_deg (by omega) hkn F hdivk 1 ds (by omega) b
  have hrm := rm_min_distance (k - 1) g hdeg hlive
  have hdm : (2 : Int) ^ (k - 1) * (2 : Int) ^ (n - (k - 1)) = (2 : Int) ^ n := by
    rw [← int_pow_add]; congr 1; omega
  have hoc : (2 : Int) ^ (n - (k - 1)) ≤ oddCount g :=
    Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (k - 1))
  have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
    have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
    omega
  have hpt : ∀ b : Vec n,
      walshBool F b * walshBool F b ≤
      B * B - (B * B - (B - m) * (B - m)) * (if g b % 2 = 1 then 1 else 0) := by
    intro b
    obtain ⟨hlo, hhi⟩ := hcap b
    by_cases hg : g b % 2 = 1
    · simp only [hg, ↓reduceIte, Int.mul_one]
      have h2db : (2 * m) ∣ walshBool F b := by
        obtain ⟨t, ht⟩ := hdivk b
        have hqt : walshBool F b / m = t := by
          rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
        dsimp only [g] at hg; rw [hqt] at hg
        exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
      have hab := abs_le_sub_of_even_mod hm hlo hhi ⟨q, hB⟩ h2db
      have hsq := sq_le_of_abs_le hab.1 hab.2
      omega
    · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
      exact sq_le_of_abs_le hlo hhi
  have hsum := sumVecs_mono hpt
  rw [walshBool_parseval, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
  change (2 : Int) ^ (2 * n) ≤
    (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
  have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
  have hlin := lin_energy_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (k - 1))) (B * B) ((B - m) * (B - m))
  dsimp only [m] at hsum hmul hlin
  omega

/-- **Master Theorem I-B (Balanced Tier-A 2-Adic RM Cascade):**
    Sharp balanced version (using `W_F(0) = 0`).
    Let `n ≥ 3`, `2 ≤ k ≤ n - 1`, and `B = 2^k * (2q + 1)` (`q ≥ 0`). If
    `(2^n - 2^(n - (k - 1))) * B^2 + (2^(n - (k - 1)) - 1) * (B - 2^k)^2 < 2^(2n)`,
    then NO balanced `n`-variable Boolean function satisfies `|W_F(a)| ≤ B` for all `a`. -/
theorem balanced_tierA_exclusion {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (F : Vec n → Bool) (hbal : isBalanced n F)
    (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           ((2 : Int) ^ (n - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) : False := by
  have hBk : (2 : Int) ^ k ≤ B := by
    rw [hB]; have := two_pow_pos k
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ k)
    omega
  have hzero : walshBool F zeroVec = 0 := walshBool_zero_of_balanced F hbal
  have hbal_step : ∀ j : Nat, 2 ≤ j → j < k →
      (∀ a, (2 : Int) ^ j ∣ walshBool F a) →
      ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a := by
    intro j hj2 hjk hdiv
    let mj : Int := (2 : Int) ^ j
    have hmj : 0 < mj := two_pow_pos j
    have h2mj : (2 : Int) ^ (j + 1) = 2 * mj := by rw [Int.pow_succ, Int.mul_comm]
    have hBj : (2 : Int) ^ (j + 1) ∣ B := by
      rw [hB]; exact dvd_mul_right_of_dvd (two_pow_dvd_of_le (by omega))
    by_cases hall : ∀ a, (2 : Int) ^ (j + 1) ∣ walshBool F a
    · exact hall
    · exfalso
      let g : Vec n → Int := fun a => walshBool F a / mj + 0
      have hlive : ∃ a, g a % 2 = 1 := by
        apply Classical.byContradiction; intro h; apply hall; intro a
        have hne : g a % 2 ≠ 1 := fun e => h ⟨a, e⟩
        obtain ⟨t, ht⟩ := hdiv a
        have hqt : walshBool F a / mj = t := by
          rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
        have ht2 : t % 2 = 0 := by dsimp only [g] at hne; rw [hqt, Int.add_zero] at hne; omega
        rw [h2mj, ht]
        exact ⟨t / 2, by rw [Int.mul_comm 2 mj, Int.mul_assoc]; congr 1; omega⟩
      have hdeg : ∀ ds : List (Vec n), ds.length = (j - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
        intro ds hlen a
        exact walshBool_quotient_deg (by omega) (by omega) F hdiv 0 ds (by omega) a
      have hrm := rm_min_distance (j - 1) g hdeg hlive
      have hdm : (2 : Int) ^ (j - 1) * (2 : Int) ^ (n - (j - 1)) = (2 : Int) ^ n := by
        rw [← int_pow_add]; congr 1; omega
      have hoc : (2 : Int) ^ (n - (j - 1)) ≤ oddCount g :=
        Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (j - 1))
      have hmj_le_B : mj ≤ B := by
        have : mj ≤ (2 : Int) ^ k := by
          have hk' : k = j + (k - j) := by omega
          conv => rhs; rw [hk', int_pow_add]
          dsimp only [mj]
          have := two_pow_pos (k - j)
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (2 : Int) ^ (k - j) by omega)
                    (by omega : 0 ≤ (2 : Int) ^ j)
          rw [Int.mul_one] at this; exact this
        omega
      have hdiff_nn : 0 ≤ B * B - (B - mj) * (B - mj) := by
        have : (B - mj) * (B - mj) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
        omega
      have hg0 : g zeroVec % 2 = 0 := by simp [g, hzero]
      have hpt : ∀ a : Vec n,
          walshBool F a * walshBool F a + (if isZeroVec a then B * B else 0) ≤
          B * B - (B * B - (B - mj) * (B - mj)) * (if g a % 2 = 1 then 1 else 0) := by
        intro a
        cases ha0 : isZeroVec a
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          obtain ⟨hlo, hhi⟩ := hcap a
          by_cases hg : g a % 2 = 1
          · simp only [hg, ↓reduceIte, Int.mul_one]
            have hnd : ¬ (2 * mj) ∣ walshBool F a := by
              intro h2d; obtain ⟨u, hu⟩ := h2d
              have hqt : walshBool F a / mj = 2 * u := by
                have : walshBool F a = mj * (2 * u) := by rw [hu, Int.mul_comm 2 mj, Int.mul_assoc]
                rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
              dsimp only [g] at hg; rw [hqt, Int.add_zero] at hg; omega
            have hab := abs_le_sub_of_mod hmj hlo hhi (h2mj ▸ hBj) (hdiv a) hnd
            have hsq := sq_le_of_abs_le hab.1 hab.2; omega
          · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
            exact sq_le_of_abs_le hlo hhi
        · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
          subst haz; simp [hzero, hg0]
      have hsum := sumVecs_mono hpt
      rw [sumVecs_add, walshBool_parseval, sumVecs_delta_zero,
          sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
      change (2 : Int) ^ (2 * n) + B * B ≤
        (2 : Int) ^ n * (B * B) - (B * B - (B - mj) * (B - mj)) * oddCount g at hsum
      have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
      have hEj_eq := energy_deficit_identity (n := n) (r := j) (by omega) (by omega) B
      have hEk_eq := energy_deficit_identity (n := n) (r := k) (by omega) (by omega) B
      have hEk_rew := (lin_energy_sub1_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (k - 1)))
                        (B * B) ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k))).symm
      have hpow_lt : (2 : Int) ^ (n + j + 1) < (2 : Int) ^ (n + k + 1) :=
        two_pow_lt_of_lt (by omega)
      have hsq_le : (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) ≤ B * B := by
        have := two_pow_pos k; exact sq_le_of_abs_le (by omega) (by omega)
      dsimp only [mj] at hsum hmul
      omega
  -- Induct j from 2 up to k:
  have hdiv_all : ∀ j : Nat, 2 ≤ j → j ≤ k → ∀ a : Vec n, (2 : Int) ^ j ∣ walshBool F a := by
    intro j hj2 hjk
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases h2 : j' = 1
      · subst h2; exact walshBool_dvd_four_of_balanced (by omega) F hbal
      · exact hbal_step j' (by omega) (by omega) (ih (by omega) (by omega))
  have hdivk := hdiv_all k hk2 (Nat.le_refl k)
  -- Final step at j = k: g(a) = W_F(a)/2^k + 1 has g(0) = 1 (ALWAYS LIVE!)
  let m : Int := (2 : Int) ^ k
  have hm : 0 < m := two_pow_pos k
  let g : Vec n → Int := fun a => walshBool F a / m + 1
  have hg0 : g zeroVec % 2 = 1 := by simp [g, hzero]
  have hdeg : ∀ ds : List (Vec n), ds.length = (k - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
    intro ds hlen a
    exact walshBool_quotient_deg (by omega) hkn F hdivk 1 ds (by omega) a
  have hrm := rm_min_distance (k - 1) g hdeg ⟨zeroVec, hg0⟩
  have hdm : (2 : Int) ^ (k - 1) * (2 : Int) ^ (n - (k - 1)) = (2 : Int) ^ n := by
    rw [← int_pow_add]; congr 1; omega
  have hoc : (2 : Int) ^ (n - (k - 1)) ≤ oddCount g :=
    Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (k - 1))
  have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
    have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
    omega
  have hpt : ∀ a : Vec n,
      walshBool F a * walshBool F a + (if isZeroVec a then (B - m) * (B - m) else 0) ≤
      B * B - (B * B - (B - m) * (B - m)) * (if g a % 2 = 1 then 1 else 0) := by
    intro a
    cases ha0 : isZeroVec a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      obtain ⟨hlo, hhi⟩ := hcap a
      by_cases hg : g a % 2 = 1
      · simp only [hg, ↓reduceIte, Int.mul_one]
        have h2da : (2 * m) ∣ walshBool F a := by
          obtain ⟨t, ht⟩ := hdivk a
          have hqt : walshBool F a / m = t := by
            rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
          dsimp only [g] at hg; rw [hqt] at hg
          exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
        have hab := abs_le_sub_of_even_mod hm hlo hhi ⟨q, hB⟩ h2da
        have hsq := sq_le_of_abs_le hab.1 hab.2; omega
      · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        exact sq_le_of_abs_le hlo hhi
    · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
      subst haz; simp [hzero, hg0]; omega
  have hsum := sumVecs_mono hpt
  rw [sumVecs_add, walshBool_parseval, sumVecs_delta_zero,
      sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
  change (2 : Int) ^ (2 * n) + (B - m) * (B - m) ≤
    (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
  have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
  have hlin := lin_energy_sub1_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (k - 1))) (B * B) ((B - m) * (B - m))
  dsimp only [m] at hsum hmul hlin
  omega

/-- Textbook nonlinearity wrapper for Master Theorem I-B (`balanced_tierA_exclusion`). -/
theorem balanced_tierA_no_nl {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           ((2 : Int) ^ (n - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n))
    (d : Int) (hd : (2 : Int) ^ n - 2 * d ≤ B) :
    ¬ ∃ F : Vec n → Bool, isBalanced n F ∧ hasNonlinearityAtLeast n F d := by
  rintro ⟨F, hbal, hnl⟩
  exact balanced_tierA_exclusion hk2 hkn F hbal B q hq hB
    (abs_walshBool_le_of_nl F d B hnl hd) hEk

/-! ## Section 4: Master Theorem II (Hyperplane `L`-Descent Cascade — Tier B) -/

/-- Involutive coordinate swap of index `0` and index `p` in `F_2^(n+1)`. -/
def swap0 {n : Nat} (p : Fin (n + 1)) (x : Vec (n + 1)) : Vec (n + 1) :=
  fun i => if i = ⟨0, Nat.zero_lt_succ n⟩ then x p
           else if i = p then x ⟨0, Nat.zero_lt_succ n⟩
           else x i

theorem swap0_invol {n : Nat} (p : Fin (n + 1)) (x : Vec (n + 1)) :
    swap0 p (swap0 p x) = x := by
  funext i; unfold swap0
  by_cases hi0 : i = ⟨0, Nat.zero_lt_succ n⟩
  · subst hi0
    by_cases hp0 : p = ⟨0, Nat.zero_lt_succ n⟩
    · subst hp0; simp only [↓reduceIte]
    · simp only [↓reduceIte, hp0]
  · by_cases hip : i = p
    · subst hip; simp only [hi0, ↓reduceIte]
    · simp only [hi0, hip, ↓reduceIte]

theorem dot_update {m : Nat} (q : Fin m) (u v : Vec m) (bu bv : Bool) :
    dot (fun i => if i = q then bu else u i) (fun i => if i = q then bv else v i) =
    xor (xor (bu && bv) (u q && v q)) (dot u v) := by
  induction m with
  | zero => exact Fin.elim0 q
  | succ m ih =>
    cases q with
    | mk j hj =>
      cases j with
      | zero =>
        have htail1 : tailVec (fun i => if i = ⟨0, hj⟩ then bu else u i) = tailVec u := by
          funext ⟨r, hr⟩
          have hne : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨0, hj⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [tailVec, hne, ↓reduceIte]
        have htail2 : tailVec (fun i => if i = ⟨0, hj⟩ then bv else v i) = tailVec v := by
          funext ⟨r, hr⟩
          have hne : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨0, hj⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [tailVec, hne, ↓reduceIte]
        unfold dot
        rw [htail1, htail2]
        simp only [↓reduceIte]
        cases bu <;> cases bv <;> cases u ⟨0, hj⟩ <;> cases v ⟨0, hj⟩ <;>
          cases dot (tailVec u) (tailVec v) <;> rfl
      | succ j' =>
        have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
          intro h; cases h
        have htail1 : tailVec (fun i => if i = ⟨j' + 1, hj⟩ then bu else u i) =
            (fun i => if i = ⟨j', Nat.lt_of_succ_lt_succ hj⟩ then bu else tailVec u i) := by
          funext ⟨r, hr⟩
          simp only [tailVec]
          by_cases heq : r = j'
          · subst heq; simp
          · have hne1 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
              intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
            have hne2 : (⟨r, hr⟩ : Fin m) ≠ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := by
              intro h; exact heq (Fin.mk.inj h)
            simp [hne1, hne2]
        have htail2 : tailVec (fun i => if i = ⟨j' + 1, hj⟩ then bv else v i) =
            (fun i => if i = ⟨j', Nat.lt_of_succ_lt_succ hj⟩ then bv else tailVec v i) := by
          funext ⟨r, hr⟩
          simp only [tailVec]
          by_cases heq : r = j'
          · subst heq; simp
          · have hne1 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
              intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
            have hne2 : (⟨r, hr⟩ : Fin m) ≠ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ := by
              intro h; exact heq (Fin.mk.inj h)
            simp [hne1, hne2]
        unfold dot
        rw [htail1, htail2]
        simp only [h0, ↓reduceIte]
        rw [ih ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (tailVec u) (tailVec v)]
        change xor (u ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
               (xor (xor (bu && bv) (u ⟨j' + 1, hj⟩ && v ⟨j' + 1, hj⟩))
                    (dot (tailVec u) (tailVec v))) =
               xor (xor (bu && bv) (u ⟨j' + 1, hj⟩ && v ⟨j' + 1, hj⟩))
               (xor (u ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩)
                    (dot (tailVec u) (tailVec v)))
        cases (u ⟨0, Nat.zero_lt_succ m⟩ && v ⟨0, Nat.zero_lt_succ m⟩) <;>
          cases (xor (bu && bv) (u ⟨j' + 1, hj⟩ && v ⟨j' + 1, hj⟩)) <;>
          cases dot (tailVec u) (tailVec v) <;> rfl

theorem swap0_dot {n : Nat} (p : Fin (n + 1)) (a x : Vec (n + 1)) :
    dot (swap0 p a) (swap0 p x) = dot a x := by
  cases p with
  | mk k hk =>
    cases k with
    | zero =>
      have hId : ∀ v : Vec (n + 1), swap0 ⟨0, hk⟩ v = v := by
        intro v; funext i; unfold swap0
        by_cases h : i = ⟨0, hk⟩
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte]
      rw [hId a, hId x]
    | succ k' =>
      let q : Fin n := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      have htSwap : ∀ v : Vec (n + 1),
          tailVec (swap0 ⟨k' + 1, hk⟩ v) =
          (fun i => if i = q then v ⟨0, Nat.zero_lt_succ n⟩ else tailVec v i) := by
        intro v; funext ⟨r, hr⟩
        simp only [tailVec, swap0]
        have hne0 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
          intro h; cases h
        simp only [hne0, ↓reduceIte]
        by_cases heq : r = k'
        · subst heq; simp [q]
        · have h1 : (⟨r + 1, Nat.succ_lt_succ hr⟩ : Fin (n + 1)) ≠ ⟨k' + 1, hk⟩ := by
            intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
          have h2 : (⟨r, hr⟩ : Fin n) ≠ q := by
            intro h; exact heq (Fin.mk.inj h)
          simp [h1, h2]
      unfold dot
      rw [htSwap a, htSwap x, dot_update q (tailVec a) (tailVec x)]
      simp only [swap0, ↓reduceIte]
      change xor (a ⟨k' + 1, hk⟩ && x ⟨k' + 1, hk⟩)
             (xor (xor (a ⟨0, Nat.zero_lt_succ n⟩ && x ⟨0, Nat.zero_lt_succ n⟩)
                       (a ⟨k' + 1, hk⟩ && x ⟨k' + 1, hk⟩))
                  (dot (tailVec a) (tailVec x))) =
             xor (a ⟨0, Nat.zero_lt_succ n⟩ && x ⟨0, Nat.zero_lt_succ n⟩)
                 (dot (tailVec a) (tailVec x))
      cases (a ⟨k' + 1, hk⟩ && x ⟨k' + 1, hk⟩) <;>
        cases (a ⟨0, Nat.zero_lt_succ n⟩ && x ⟨0, Nat.zero_lt_succ n⟩) <;>
        cases dot (tailVec a) (tailVec x) <;> rfl

theorem sumVecs_swap0 {n : Nat} (p : Fin (n + 1)) (f : Vec (n + 1) → Int) :
    sumVecs (fun x => f (swap0 p x)) = sumVecs f := by
  cases p with
  | mk k hk =>
    cases k with
    | zero =>
      apply sumVecs_congr; intro x
      have hId : swap0 ⟨0, hk⟩ x = x := by
        funext i; unfold swap0
        by_cases h : i = ⟨0, hk⟩
        · subst h; simp only [↓reduceIte]
        · simp only [h, ↓reduceIte]
      rw [hId]
    | succ k' =>
      let q : Fin n := ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      have hsplit : ∀ (m : Nat) (q : Fin m) (h : Bool → Vec m → Int),
          sumVecs (fun v : Vec m => h (v q) (fun i => if i = q then false else v i)) +
          sumVecs (fun v : Vec m => h (v q) (fun i => if i = q then true else v i)) =
          sumVecs (fun v : Vec m => h false v) + sumVecs (fun v : Vec m => h true v) := by
        intro m; induction m with
        | zero => intro q; exact Fin.elim0 q
        | succ m ih =>
          intro q h
          cases q with
          | mk j hj =>
            cases j with
            | zero =>
              simp only [sumVecs]
              have hc : ∀ (b1 b2 : Bool) (w : Vec m),
                  (fun i : Fin (m + 1) => if i = ⟨0, hj⟩ then b2 else consVec b1 w i) =
                  consVec b2 w := by
                intro b1 b2 w; funext ⟨r, hr⟩; cases r <;> rfl
              simp only [consVec_head, hc]
              omega
            | succ j' =>
              let q' : Fin m := ⟨j', Nat.lt_of_succ_lt_succ hj⟩
              simp only [sumVecs]
              have hc : ∀ (b1 b2 : Bool) (w : Vec m),
                  (fun i : Fin (m + 1) => if i = ⟨j' + 1, hj⟩ then b2 else consVec b1 w i) =
                  consVec b1 (fun i => if i = q' then b2 else w i) := by
                intro b1 b2 w; funext ⟨r, hr⟩
                cases r with
                | zero => rfl
                | succ r' =>
                  simp only [consVec]
                  by_cases heq : r' = j'
                  · subst heq; simp [q']
                  · have h1 : (⟨r' + 1, hr⟩ : Fin (m + 1)) ≠ ⟨j' + 1, hj⟩ := by
                      intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
                    have h2 : (⟨r', Nat.lt_of_succ_lt_succ hr⟩ : Fin m) ≠ q' := by
                      intro h; exact heq (Fin.mk.inj h)
                    simp [h1, h2]
              have hval : ∀ (b1 : Bool) (w : Vec m), consVec b1 w ⟨j' + 1, hj⟩ = w q' := fun _ _ => rfl
              simp only [hc, hval]
              have ih0 := ih q' (fun b w => h b (consVec false w))
              have ih1 := ih q' (fun b w => h b (consVec true w))
              omega
      have hswap_eq : ∀ (b : Bool) (v : Vec n),
          swap0 ⟨k' + 1, hk⟩ (consVec b v) =
          consVec (v q) (fun i => if i = q then b else v i) := by
        intro b v; funext ⟨r, hr⟩
        cases r with
        | zero => simp [swap0, consVec, q]
        | succ r' =>
          simp only [swap0, consVec]
          have hne0 : (⟨r' + 1, hr⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
            intro h; cases h
          simp only [hne0, ↓reduceIte]
          by_cases heq : r' = k'
          · subst heq; simp [q]
          · have h1 : (⟨r' + 1, hr⟩ : Fin (n + 1)) ≠ ⟨k' + 1, hk⟩ := by
              intro h; exact heq (Nat.succ.inj (Fin.mk.inj h))
            have h2 : (⟨r', Nat.lt_of_succ_lt_succ hr⟩ : Fin n) ≠ q := by
              intro h; exact heq (Fin.mk.inj h)
            simp [h1, h2]
      simp only [sumVecs, hswap_eq]
      exact hsplit n q (fun b v => f (consVec b v))

def shear {n : Nat} (s : Vec (n + 1)) (x : Vec (n + 1)) : Vec (n + 1) :=
  consVec (dot s x) (tailVec x)

def shearT {n : Nat} (s : Vec (n + 1)) (a : Vec (n + 1)) : Vec (n + 1) :=
  consVec (a ⟨0, Nat.zero_lt_succ n⟩)
          (if a ⟨0, Nat.zero_lt_succ n⟩ then xorVec (tailVec a) (tailVec s) else tailVec a)

theorem shear_dot {n : Nat} (s a x : Vec (n + 1))
    (hs : s ⟨0, Nat.zero_lt_succ n⟩ = true) :
    dot a (shearT s x) = dot (shear s a) x := by
  have hs0 : dot s a = xor (a ⟨0, Nat.zero_lt_succ n⟩) (dot (tailVec s) (tailVec a)) := by
    conv => lhs; rw [← consVec_eta s, ← consVec_eta a, dot_cons, hs, Bool.true_and]
  unfold shear shearT
  conv => lhs; rw [← consVec_eta a, dot_cons]
  conv => rhs; rw [← consVec_eta x, dot_cons, hs0]
  cases hx0 : x ⟨0, Nat.zero_lt_succ n⟩
  · simp only [Bool.and_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.and_true, ↓reduceIte, dot_xor_right, dot_comm (tailVec a) (tailVec s)]
    cases a ⟨0, Nat.zero_lt_succ n⟩ <;> cases dot (tailVec s) (tailVec a) <;>
      cases dot (tailVec a) (tailVec x) <;> rfl

theorem sumVecs_shearT {n : Nat} (s : Vec (n + 1)) (f : Vec (n + 1) → Int) :
    sumVecs (fun x => f (shearT s x)) = sumVecs f := by
  have h0 : ∀ v : Vec n, shearT s (consVec false v) = consVec false v := fun _ => rfl
  have h1 : ∀ v : Vec n, shearT s (consVec true v) = consVec true (xorVec v (tailVec s)) := fun _ => rfl
  simp only [sumVecs, h0, h1]
  rw [sumVecs_xor_shift (tailVec s) (fun v => f (consVec true v))]

theorem shear_dot_s {n : Nat} (s : Vec (n + 1))
    (hs : s ⟨0, Nat.zero_lt_succ n⟩ = true) (b : Bool) (a' : Vec n) :
    dot (shear s (consVec b a')) s = b := by
  have h1 : dot s (consVec b a') = xor b (dot (tailVec s) a') := by
    conv => lhs; rw [← consVec_eta s, dot_cons, hs, Bool.true_and]
  unfold shear
  rw [tailVec_cons, h1]
  conv => lhs; arg 2; rw [← consVec_eta s]
  rw [dot_cons, hs, Bool.and_true, dot_comm a' (tailVec s)]
  cases b <;> cases dot (tailVec s) a' <;> rfl

theorem shear_invol {n : Nat} (s a : Vec (n + 1))
    (hs : s ⟨0, Nat.zero_lt_succ n⟩ = true) :
    shear s (shear s a) = a := by
  have hhd : dot s (shear s a) = a ⟨0, Nat.zero_lt_succ n⟩ := by
    rw [dot_comm, ← consVec_eta a]
    exact shear_dot_s s hs (a ⟨0, Nat.zero_lt_succ n⟩) (tailVec a)
  unfold shear
  rw [tailVec_cons]
  have h2 : dot s (consVec (dot s a) (tailVec a)) = a ⟨0, Nat.zero_lt_succ n⟩ := hhd
  rw [h2, consVec_eta]

/-- Any function `g : F_2^n → ℤ` with `g(0) ≡ 0 (mod 2)` and all 2nd differences even
    is linear modulo 2: `g(a) % 2 = if dot s a then 1 else 0` for a vector `s`. -/
theorem linear_mod2_of_diffs2 {n : Nat} (g : Vec n → Int)
    (hg0 : g zeroVec % 2 = 0)
    (hdeg : ∀ d1 d2 a : Vec n, diffs [d1, d2] g a % 2 = 0) :
    ∃ s : Vec n, ∀ a : Vec n, g a % 2 = if dot s a then 1 else 0 := by
  have hadd : ∀ u v : Vec n, g (xorVec u v) % 2 = (g u + g v) % 2 := by
    intro u v
    have hd := hdeg u v zeroVec
    simp only [diffs, diff, xorVec_zero_left] at hd
    rw [xorVec_comm v u] at hd
    omega
  clear hdeg
  induction n with
  | zero =>
    refine ⟨zeroVec, fun a => ?_⟩
    have ha : a = zeroVec := by funext i; exact Fin.elim0 i
    subst ha; simp [dot_zero_left, hg0]
  | succ m ih =>
    let g' : Vec m → Int := fun v => g (consVec false v)
    have hg'0 : g' zeroVec % 2 = 0 := by
      dsimp only [g']; rw [← zeroVec_cons]; exact hg0
    have hadd' : ∀ u v : Vec m, g' (xorVec u v) % 2 = (g' u + g' v) % 2 := by
      intro u v
      have := hadd (consVec false u) (consVec false v)
      rw [xorVec_cons, Bool.xor_false] at this
      exact this
    obtain ⟨s', hs'⟩ := ih g' hg'0 hadd'
    let e0 : Vec (m + 1) := consVec true zeroVec
    let b0 : Bool := decide (g e0 % 2 = 1)
    refine ⟨consVec b0 s', fun a => ?_⟩
    conv => lhs; rw [← consVec_eta a]
    conv => rhs; rw [← consVec_eta a]
    cases ha0 : a ⟨0, Nat.zero_lt_succ m⟩
    · rw [dot_cons, Bool.and_false, Bool.false_xor]
      exact hs' (tailVec a)
    · have hdecomp : consVec true (tailVec a) = xorVec e0 (consVec false (tailVec a)) := by
        simp only [e0, xorVec_cons, Bool.xor_false, xorVec_zero_left]
      conv => lhs; rw [hdecomp, hadd]
      rw [dot_cons, Bool.and_true]
      have ht := hs' (tailVec a)
      dsimp only [g'] at ht
      have hb0 : g e0 % 2 = if b0 then 1 else 0 := by
        dsimp only [b0]; by_cases h : g e0 % 2 = 1 <;> simp [h] <;> omega
      cases hb : b0 <;> cases hd : dot s' (tailVec a) <;>
        simp [hb, hd] at hb0 ht ⊢ <;> omega

theorem half_quotient_deg {m j : Nat} (hj2 : 2 ≤ j)
    (v L : Vec m → Int) (hrepr : ∀ a, L a = 2 * walsh v a)
    (hdiv : ∀ a, (2 : Int) ^ j ∣ L a) (c : Int) :
    ∀ ds : List (Vec m), ds.length = j → ∀ a,
      diffs ds (fun b => L b / (2 : Int) ^ j + c) a % 2 = 0 := by
  intro ds hlen a
  let M : Int := (2 : Int) ^ j
  have hM : 0 < M := two_pow_pos j
  have hne : ds ≠ [] := by intro h; simp [h] at hlen; omega
  have hmul : ∀ b, M * (L b / M + c) = L b + M * c := by
    intro b; obtain ⟨t, ht⟩ := hdiv b
    have hqt : L b / M = t := by rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hM)]
    rw [hqt, Int.mul_add, ht]
  have e := diffs_mul_left ds M (fun b => L b / M + c) a
  have hadd : ∀ b, L b + M * c = L b - (-(M * c)) := fun b => by omega
  rw [diffs_congr ds hmul a, diffs_congr ds hadd a, diffs_sub,
      diffs_const ds hne (-(M * c)) a, Int.sub_zero,
      diffs_congr ds hrepr a, diffs_mul_left] at e
  obtain ⟨z, hz⟩ := diffs_walsh_dvd ds v a
  rw [hlen] at hz
  have hz' : M * diffs ds (fun b => L b / M + c) a = M * (2 * z) := by
    rw [← e, hz]; dsimp only [M]; rw [Int.mul_left_comm]
  have heq := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM) hz'
  rw [heq]; omega

theorem half_space_energy_bound {m r : Nat} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (v L : Vec m → Int) (hrepr : ∀ a, L a = 2 * walsh v a) (hdc : L zeroVec = 0)
    (B' q : Int) (hq : 0 ≤ q) (hB' : B' = (2 : Int) ^ r * (2 * q + 1))
    (hcap : ∀ a, -B' ≤ L a ∧ L a ≤ B')
    (hdiv8 : ∀ a, (8 : Int) ∣ L a) :
    sumVecs (fun a => L a * L a) ≤
      ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
      ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) := by
  let E_top : Int :=
    ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
    ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r))
  have hB'r : (2 : Int) ^ r ≤ B' := by
    rw [hB']; have := two_pow_pos r
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ r)
    omega
  have hstep : ∀ j : Nat, 3 ≤ j → j < r →
      (∀ a, (2 : Int) ^ j ∣ L a) →
      (sumVecs (fun a => L a * L a) ≤ E_top) ∨ (∀ a, (2 : Int) ^ (j + 1) ∣ L a) := by
    intro j hj3 hjr hdiv
    by_cases hall : ∀ a, (2 : Int) ^ (j + 1) ∣ L a
    · exact Or.inr hall
    · left
      let mj : Int := (2 : Int) ^ j
      have hmj : 0 < mj := two_pow_pos j
      have h2mj : (2 : Int) ^ (j + 1) = 2 * mj := by rw [Int.pow_succ, Int.mul_comm]
      have hB'j : (2 : Int) ^ (j + 1) ∣ B' := by
        rw [hB']; exact dvd_mul_right_of_dvd (two_pow_dvd_of_le (by omega))
      let g : Vec m → Int := fun a => L a / mj + 0
      have hlive : ∃ a, g a % 2 = 1 := by
        apply Classical.byContradiction; intro h; apply hall; intro a
        have hne : g a % 2 ≠ 1 := fun e => h ⟨a, e⟩
        obtain ⟨t, ht⟩ := hdiv a
        have hqt : L a / mj = t := by rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
        have ht2 : t % 2 = 0 := by dsimp only [g] at hne; rw [hqt, Int.add_zero] at hne; omega
        rw [h2mj, ht]
        exact ⟨t / 2, by rw [Int.mul_comm 2 mj, Int.mul_assoc]; congr 1; omega⟩
      have hdeg : ∀ ds : List (Vec m), ds.length = (j - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
        intro ds hlen a
        exact half_quotient_deg (by omega) v L hrepr hdiv 0 ds (by omega) a
      have hrm_d := rm_min_distance (j - 1) g hdeg hlive
      have hdm : (2 : Int) ^ (j - 1) * (2 : Int) ^ (m - (j - 1)) = (2 : Int) ^ m := by
        rw [← int_pow_add]; congr 1; omega
      have hoc : (2 : Int) ^ (m - (j - 1)) ≤ oddCount g :=
        Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm_d) (two_pow_pos (j - 1))
      have hmj_le : mj ≤ B' := by
        have : mj ≤ (2 : Int) ^ r := by
          have hr' : r = j + (r - j) := by omega
          conv => rhs; rw [hr', int_pow_add]
          dsimp only [mj]
          have := two_pow_pos (r - j)
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (2 : Int) ^ (r - j) by omega)
                    (by omega : 0 ≤ (2 : Int) ^ j)
          rw [Int.mul_one] at this; exact this
        omega
      have hdiff_nn : 0 ≤ B' * B' - (B' - mj) * (B' - mj) := by
        have : (B' - mj) * (B' - mj) ≤ B' * B' := sq_le_of_abs_le (by omega) (by omega)
        omega
      have hg0 : g zeroVec % 2 = 0 := by simp [g, hdc]
      have hpt : ∀ a : Vec m,
          L a * L a + (if isZeroVec a then B' * B' else 0) ≤
          B' * B' - (B' * B' - (B' - mj) * (B' - mj)) * (if g a % 2 = 1 then 1 else 0) := by
        intro a
        cases ha0 : isZeroVec a
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          obtain ⟨hlo, hhi⟩ := hcap a
          by_cases hg : g a % 2 = 1
          · simp only [hg, ↓reduceIte, Int.mul_one]
            have hnd : ¬ (2 * mj) ∣ L a := by
              intro h2d; obtain ⟨u, hu⟩ := h2d
              have hqt : L a / mj = 2 * u := by
                have : L a = mj * (2 * u) := by rw [hu, Int.mul_comm 2 mj, Int.mul_assoc]
                rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hmj)]
              dsimp only [g] at hg; rw [hqt, Int.add_zero] at hg; omega
            have hab := abs_le_sub_of_mod hmj hlo hhi (h2mj ▸ hB'j) (hdiv a) hnd
            have hsq := sq_le_of_abs_le hab.1 hab.2; omega
          · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
            exact sq_le_of_abs_le hlo hhi
        · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
          subst haz; simp [hdc, hg0]
      have hsum := sumVecs_mono hpt
      rw [sumVecs_add, sumVecs_delta_zero, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
      change sumVecs (fun a => L a * L a) + B' * B' ≤
        (2 : Int) ^ m * (B' * B') - (B' * B' - (B' - mj) * (B' - mj)) * oddCount g at hsum
      have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
      have hEj_eq := energy_deficit_identity (n := m) (r := j) (by omega) (by omega) B'
      have hEr_eq := energy_deficit_identity (n := m) (r := r) (by omega) hrm B'
      have hEtop_rew : E_top =
          (2 : Int) ^ m * (B' * B') -
          (B' * B' - (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) * (2 : Int) ^ (m - (r - 1)) -
          (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) :=
        (lin_energy_sub1_eq ((2 : Int) ^ m) ((2 : Int) ^ (m - (r - 1)))
          (B' * B') ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r))).symm
      have hpow_lt : (2 : Int) ^ (m + j + 1) < (2 : Int) ^ (m + r + 1) :=
        two_pow_lt_of_lt (by omega)
      have hsq_le : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) ≤ B' * B' := by
        have := two_pow_pos r; exact sq_le_of_abs_le (by omega) (by omega)
      dsimp only [mj] at hsum hmul
      omega
  have hind : ∀ j : Nat, 3 ≤ j → j ≤ r →
      (sumVecs (fun a => L a * L a) ≤ E_top) ∨ (∀ a, (2 : Int) ^ j ∣ L a) := by
    intro j hj3 hjr
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases h3 : j' = 2
      · subst h3; exact Or.inr (fun a => by simpa using hdiv8 a)
      · cases ih (by omega) (by omega) with
        | inl hle => exact Or.inl hle
        | inr hdiv => exact hstep j' (by omega) (by omega) hdiv
  cases hind r hr3 (Nat.le_refl r) with
  | inl hle => exact hle
  | inr hdivr =>
    let M : Int := (2 : Int) ^ r
    have hM : 0 < M := two_pow_pos r
    let g : Vec m → Int := fun a => L a / M + 1
    have hg0 : g zeroVec % 2 = 1 := by simp [g, hdc]
    have hdeg : ∀ ds : List (Vec m), ds.length = (r - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
      intro ds hlen a
      exact half_quotient_deg (by omega) v L hrepr hdivr 1 ds (by omega) a
    have hrm_dist := rm_min_distance (r - 1) g hdeg ⟨zeroVec, hg0⟩
    have hdm : (2 : Int) ^ (r - 1) * (2 : Int) ^ (m - (r - 1)) = (2 : Int) ^ m := by
      rw [← int_pow_add]; congr 1; omega
    have hoc : (2 : Int) ^ (m - (r - 1)) ≤ oddCount g :=
      Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm_dist) (two_pow_pos (r - 1))
    have hdiff_nn : 0 ≤ B' * B' - (B' - M) * (B' - M) := by
      have : (B' - M) * (B' - M) ≤ B' * B' := sq_le_of_abs_le (by omega) (by omega)
      omega
    have hpt : ∀ a : Vec m,
        L a * L a + (if isZeroVec a then (B' - M) * (B' - M) else 0) ≤
        B' * B' - (B' * B' - (B' - M) * (B' - M)) * (if g a % 2 = 1 then 1 else 0) := by
      intro a
      cases ha0 : isZeroVec a
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        obtain ⟨hlo, hhi⟩ := hcap a
        by_cases hg : g a % 2 = 1
        · simp only [hg, ↓reduceIte, Int.mul_one]
          have h2da : (2 * M) ∣ L a := by
            obtain ⟨t, ht⟩ := hdivr a
            have hqt : L a / M = t := by rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hM)]
            dsimp only [g] at hg; rw [hqt] at hg
            exact ⟨t / 2, by rw [ht, Int.mul_comm 2 M, Int.mul_assoc]; congr 1; omega⟩
          have hab := abs_le_sub_of_even_mod hM hlo hhi ⟨q, hB'⟩ h2da
          have hsq := sq_le_of_abs_le hab.1 hab.2; omega
        · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
          exact sq_le_of_abs_le hlo hhi
      · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
        subst haz; simp [hdc, hg0]; omega
    have hsum := sumVecs_mono hpt
    rw [sumVecs_add, sumVecs_delta_zero, sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
    change sumVecs (fun a => L a * L a) + (B' - M) * (B' - M) ≤
      (2 : Int) ^ m * (B' * B') - (B' * B' - (B' - M) * (B' - M)) * oddCount g at hsum
    have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
    have hlin : (2 : Int) ^ m * (B' * B') -
        (B' * B' - (B' - M) * (B' - M)) * (2 : Int) ^ (m - (r - 1)) - (B' - M) * (B' - M) = E_top :=
      lin_energy_sub1_eq ((2 : Int) ^ m) ((2 : Int) ^ (m - (r - 1))) (B' * B') ((B' - M) * (B' - M))
    omega

/-- **Master Theorem II (Balanced Tier-B Hyperplane `L`-Descent Cascade):**
    For ANY `n = m + 1` (`m ≥ 3`), `3 ≤ r ≤ m`, and `B = B' + 4` with `B' = 2^r * (2q + 1)`
    (so `B ≡ 4 (mod 8)` and `v_2(B - 4) = r`), if the single hyperplane energy inequality holds,
    then NO balanced `(m + 1)`-variable Boolean function has `|W_F(a)| ≤ B` everywhere! -/
theorem balanced_tierB_exclusion {m r : Nat} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (F : Vec (m + 1) → Bool) (hbal : isBalanced (m + 1) F)
    (B' q : Int) (hq : 0 ≤ q) (hB' : B' = (2 : Int) ^ r * (2 * q + 1))
    (hcap : ∀ a, -(B' + 4) ≤ walshBool F a ∧ walshBool F a ≤ B' + 4)
    (hE : (2 : Int) ^ m * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (m + 1))) : False := by
  let B : Int := B' + 4
  have hB'r : (2 : Int) ^ r ≤ B' := by
    rw [hB']; have := two_pow_pos r
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ r)
    omega
  have h8B' : (8 : Int) ∣ B' := by
    rw [hB']; have : r = 3 + (r - 3) := by omega
    rw [this, int_pow_add]
    exact ⟨(2 : Int) ^ (r - 3) * (2 * q + 1), by simp [Int.mul_assoc]⟩
  have hBodd4 : ∃ t : Int, B = 4 * (2 * t + 1) := by
    obtain ⟨u, hu⟩ := h8B'
    exact ⟨u, by dsimp only [B]; omega⟩
  have hdiv4 : ∀ a : Vec (m + 1), (4 : Int) ∣ walshBool F a :=
    walshBool_dvd_four_of_balanced (by omega) F hbal
  have hzero : walshBool F zeroVec = 0 := walshBool_zero_of_balanced F hbal
  let g2 : Vec (m + 1) → Int := fun a => walshBool F a / 4
  have hg2_0 : g2 zeroVec % 2 = 0 := by simp [g2, hzero]
  have hg2_deg : ∀ d1 d2 a : Vec (m + 1), diffs [d1, d2] g2 a % 2 = 0 := by
    intro d1 d2 a
    have h := walshBool_quotient_deg (j := 2) (by decide) (by omega) F hdiv4 0 [d1, d2] rfl a
    simpa only [g2, Int.add_zero] using h
  obtain ⟨s, hs⟩ := linear_mod2_of_diffs2 g2 hg2_0 hg2_deg
  by_cases hs0 : s = zeroVec
  · have hpt : ∀ a : Vec (m + 1),
        walshBool F a * walshBool F a + (if isZeroVec a then B' * B' else 0) ≤ B' * B' := by
      intro a
      cases ha0 : isZeroVec a
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
        have h8a : (8 : Int) ∣ walshBool F a := by
          obtain ⟨t, ht⟩ := hdiv4 a
          have hqt : g2 a = t := by dsimp only [g2]; rw [ht]; omega
          have hdot := hs a; rw [hs0, dot_zero_left] at hdot; simp at hdot
          rw [hqt] at hdot
          exact ⟨t / 2, by omega⟩
        obtain ⟨hlo, hhi⟩ := hcap a
        have hab := abs_le_sub_of_even_mod (m := 4) (by decide) hlo hhi hBodd4 h8a
        have hBm : B - 4 = B' := by dsimp only [B]; omega
        rw [hBm] at hab
        exact sq_le_of_abs_le hab.1 hab.2
      · have haz : a = zeroVec := (isZeroVec_true_iff a).mp ha0
        subst haz; simp [hzero]
    have hsum := sumVecs_mono hpt
    rw [sumVecs_add, walshBool_parseval, sumVecs_delta_zero, sumVecs_const] at hsum
    have hB'pos : 0 < B' := by have := two_pow_pos r; omega
    have h2m_pos := two_pow_pos m
    have hEd := energy_deficit_identity (n := m) (r := r) (by omega) hrm B'
    have h1 : (2 : Int) ^ m * ((B' + 4) * (B' + 4)) =
        (2 : Int) ^ m * (B' * B') + 8 * ((2 : Int) ^ m * B') + 16 * (2 : Int) ^ m := by
      have hexp : (B' + 4) * (B' + 4) = B' * B' + (8 * B' + 16) := by
        rw [sq_add_expand]; omega
      rw [hexp, Int.mul_add, Int.mul_add, Int.mul_comm ((2 : Int) ^ m) 16, Int.mul_left_comm ((2 : Int) ^ m) 8 B']
      omega
    have h2 : ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
              ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) =
              (2 : Int) ^ m * (B' * B') - 4 * ((2 : Int) ^ m * B') + (2 : Int) ^ (m + r + 1) -
              (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) := by
      rw [← lin_energy_sub1_eq, hEd]
    have hpow : (2 : Int) ^ (m + 1) * (B' * B') =
        (2 : Int) ^ m * (B' * B') + (2 : Int) ^ m * (B' * B') := by
      rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ m) 2, Int.mul_assoc]; omega
    have hsq_le : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) ≤ B' * B' := by
      have := two_pow_pos r; exact sq_le_of_abs_le (by omega) (by omega)
    have hnn1 : 0 ≤ (2 : Int) ^ m * B' := Int.mul_nonneg (by omega) (by omega)
    have hnn2 : 0 ≤ (2 : Int) ^ (m + r + 1) := by have := two_pow_pos (m + r + 1); omega
    omega
  · have hexp : ∃ p : Fin (m + 1), s p = true := by
      apply Classical.byContradiction; intro h; apply hs0; funext i
      cases hsi : s i with
      | false => rfl
      | true => exact False.elim (h ⟨i, hsi⟩)
    obtain ⟨p, hp⟩ := hexp
    let s' : Vec (m + 1) := swap0 p s
    have hs'0 : s' ⟨0, Nat.zero_lt_succ m⟩ = true := by
      dsimp only [s', swap0]; simp [hp]
    let G : Vec (m + 1) → Bool := fun x => F (swap0 p (shearT s' x))
    have hspec : ∀ a : Vec (m + 1), walshBool G a = walshBool F (swap0 p (shear s' a)) := by
      intro a
      unfold walshBool walsh
      dsimp only [G]
      rw [← sumVecs_swap0 p (fun x => sign (F x) * sign (dot (swap0 p (shear s' a)) x))]
      rw [← sumVecs_shearT s' (fun x => sign (F (swap0 p x)) * sign (dot (swap0 p (shear s' a)) (swap0 p x)))]
      apply sumVecs_congr; intro x
      rw [swap0_dot, shear_dot s' (shear s' a) x hs'0, shear_invol s' a hs'0]
    let L : Vec m → Int := fun a' => walshBool G (consVec false a')
    let H : Vec m → Int := fun a' => walshBool G (consVec true a')
    let v : Vec m → Int := fun x' => (sign (G (consVec false x')) + sign (G (consVec true x'))) / 2
    have hL_repr : ∀ a' : Vec m, L a' = 2 * walsh v a' := by
      intro a'
      dsimp only [L, walshBool]
      rw [walsh_cons]
      simp only [sign, Bool.false_eq_true, ↓reduceIte, Int.one_mul]
      unfold walsh
      rw [← sumVecs_add, ← sumVecs_mul_left]
      apply sumVecs_congr; intro x'
      dsimp only [v]
      cases G (consVec false x') <;> cases G (consVec true x') <;> cases dot a' x' <;> rfl
    have hL_dc : L zeroVec = 0 := by
      dsimp only [L]; rw [hspec]
      have hz1 : shear s' (consVec false zeroVec) = zeroVec := by
        unfold shear; rw [← zeroVec_cons, dot_zero_right, tailVec_zeroVec]; exact zeroVec_cons.symm
      have hz2 : swap0 p zeroVec = zeroVec := by
        funext i; unfold swap0; by_cases h1 : i = ⟨0, Nat.zero_lt_succ m⟩ <;>
          by_cases h2 : i = p <;> simp [h1, h2, zeroVec]
      rw [hz1, hz2, hzero]
    have hL_div8 : ∀ a' : Vec m, (8 : Int) ∣ L a' := by
      intro a'
      dsimp only [L]; rw [hspec]
      let u : Vec (m + 1) := swap0 p (shear s' (consVec false a'))
      obtain ⟨t, ht⟩ := hdiv4 u
      have hdot : dot s u = false := by
        dsimp only [u]
        rw [← swap0_invol p s, swap0_dot, dot_comm (swap0 p s)]
        exact shear_dot_s s' hs'0 false a'
      have hmod := hs u; rw [hdot] at hmod; simp at hmod
      have hqt : g2 u = t := by dsimp only [g2]; rw [ht]; omega
      rw [hqt] at hmod
      exact ⟨t / 2, by rw [ht]; omega⟩
    have hL_cap : ∀ a' : Vec m, -B' ≤ L a' ∧ L a' ≤ B' := by
      intro a'
      have h8a := hL_div8 a'
      have hc := hcap (swap0 p (shear s' (consVec false a')))
      rw [← hspec] at hc
      have hab := abs_le_sub_of_even_mod (m := 4) (by decide) hc.1 hc.2 hBodd4 h8a
      have hBm : B - 4 = B' := by dsimp only [B]; omega
      rw [hBm] at hab; exact hab
    have hEL := half_space_energy_bound hr3 hrm v L hL_repr hL_dc B' q hq hB' hL_cap hL_div8
    have hEH : sumVecs (fun a' => H a' * H a') ≤ (2 : Int) ^ m * (B * B) := by
      have hpt : ∀ a' : Vec m, H a' * H a' ≤ B * B := by
        intro a'
        have hc := hcap (swap0 p (shear s' (consVec true a')))
        rw [← hspec] at hc
        exact sq_le_of_abs_le hc.1 hc.2
      have hsm := sumVecs_mono hpt
      rw [sumVecs_const] at hsm; exact hsm
    have htot : sumVecs (fun a => walshBool G a * walshBool G a) =
        sumVecs (fun a' => L a' * L a') + sumVecs (fun a' => H a' * H a') := rfl
    rw [walshBool_parseval] at htot
    dsimp only [B] at hEH
    omega

/-- Textbook nonlinearity wrapper for Master Theorem II (`balanced_tierB_exclusion`). -/
theorem balanced_tierB_no_nl {m r : Nat} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (B' q : Int) (hq : 0 ≤ q) (hB' : B' = (2 : Int) ^ r * (2 * q + 1))
    (hE : (2 : Int) ^ m * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ m - (2 : Int) ^ (m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (m + 1)))
    (d : Int) (hd : (2 : Int) ^ (m + 1) - 2 * d ≤ B' + 4) :
    ¬ ∃ F : Vec (m + 1) → Bool, isBalanced (m + 1) F ∧ hasNonlinearityAtLeast (m + 1) F d := by
  rintro ⟨F, hbal, hnl⟩
  exact balanced_tierB_exclusion hr3 hrm F hbal B' q hq hB'
    (abs_walshBool_le_of_nl F d (B' + 4) hnl hd) hE

/-! ## Section 5: Unconditional Infinite-Family Theorems (Pure `Nat` Irrationality of `√2`) -/

/-- Exact binary-digit recursion for `q(m) = ⌊2^(m - 2) * √2⌋` (`m ≥ 2`), pure `Init` (no `Nat.sqrt`). -/
def sqrtStep : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | m + 1 =>
    let q := sqrtStep m
    if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m + 1) - 3) then 2 * q + 1 else 2 * q

/-- Exact balanced Parseval peak `B_bal(2m + 1) = 4 * (sqrtStep m + 1)` (valid for all `m ≥ 2`). -/
def parsevalBalPeak (m : Nat) : Int := 4 * ((sqrtStep m : Int) + 1)

/-- Exact balanced Parseval nonlinearity ceiling `2^(2m) - B_bal(2m+1)/2`. -/
def parsevalBalNL (m : Nat) : Int := (2 : Int) ^ (2 * m) - 2 * ((sqrtStep m : Int) + 1)

/-- An odd power of 2 is NEVER a perfect square. -/
theorem odd_two_pow_ne_sq : ∀ k a : Nat, a * a ≠ 2 ^ (2 * k + 1)
  | 0, a, h => by
    have hcases : a = 0 ∨ a = 1 ∨ 2 ≤ a := by omega
    rcases hcases with rfl | rfl | h2
    · simp at h
    · simp at h
    · have : 4 ≤ a * a := Nat.mul_le_mul h2 h2
      simp at h; omega
  | k + 1, a, h => by
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [this, Nat.pow_add, Nat.mul_comm]
    rw [hpow] at h
    have ha_even : a % 2 = 0 := by
      by_cases ho : a % 2 = 0
      · exact ho
      · have h1 : a = 2 * (a / 2) + 1 := by omega
        have hsq : a * a = 4 * ((a / 2) * (a / 2) + (a / 2)) + 1 := by
          conv => lhs; rw [h1]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
          have h4 : 2 * (a / 2) * (2 * (a / 2)) = 4 * ((a / 2) * (a / 2)) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (a / 2) 2, ← Nat.mul_assoc]
          omega
        omega
    have ha2 : a = 2 * (a / 2) := by omega
    have hred : (a / 2) * (a / 2) = 2 ^ (2 * k + 1) := by
      have hsq : a * a = 4 * ((a / 2) * (a / 2)) := by
        conv => lhs; rw [ha2]
        rw [Nat.mul_assoc, Nat.mul_left_comm (a / 2) 2, ← Nat.mul_assoc]
      omega
    exact odd_two_pow_ne_sq k (a / 2) hred

theorem sqrtStep_succ {m : Nat} (hm : 2 ≤ m) :
    sqrtStep (m + 1) = 2 * sqrtStep m ∨ sqrtStep (m + 1) = 2 * sqrtStep m + 1 := by
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => omega
    | succ m'' =>
      simp only [sqrtStep]
      by_cases h : (2 * sqrtStep (m'' + 2) + 1) * (2 * sqrtStep (m'' + 2) + 1) ≤ 2 ^ (2 * (m'' + 3) - 3)
      · right; simp only [h, ↓reduceIte]
      · left; simp only [h, ↓reduceIte]

/-- `sqrtStep m` strictly brackets `2^(2m - 3)`: `q^2 < 2^(2m - 3) < (q + 1)^2` for all `m ≥ 2`. -/
theorem sqrtStep_bounds {m : Nat} (hm : 2 ≤ m) :
    sqrtStep m * sqrtStep m < 2 ^ (2 * m - 3) ∧
    2 ^ (2 * m - 3) < (sqrtStep m + 1) * (sqrtStep m + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => decide
      | succ m'' =>
        obtain ⟨hlo, hhi⟩ := ih (by omega)
        have h4 : 2 ^ (2 * (m'' + 3) - 3) = 4 * 2 ^ (2 * (m'' + 2) - 3) := by
          have : 2 * (m'' + 3) - 3 = (2 * (m'' + 2) - 3) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_comm]
        let q := sqrtStep (m'' + 2)
        have hlo' : q * q < 2 ^ (2 * (m'' + 2) - 3) := hlo
        have hhi' : 2 ^ (2 * (m'' + 2) - 3) < (q + 1) * (q + 1) := hhi
        have hsq_2q : (2 * q) * (2 * q) = 4 * (q * q) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm q 2, ← Nat.mul_assoc]
        have hsq_2q2 : (2 * q + 2) * (2 * q + 2) = 4 * ((q + 1) * (q + 1)) := by
          have : 2 * q + 2 = 2 * (q + 1) := by omega
          rw [this, Nat.mul_assoc, Nat.mul_left_comm (q + 1) 2, ← Nat.mul_assoc]
        have hne : ∀ a : Nat, a * a ≠ 2 ^ (2 * (m'' + 3) - 3) := by
          intro a
          have : 2 * (m'' + 3) - 3 = 2 * (m'' + 1) + 1 := by omega
          rw [this]; exact odd_two_pow_ne_sq (m'' + 1) a
        change (if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) *
               (if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) <
               2 ^ (2 * (m'' + 3) - 3) ∧
               2 ^ (2 * (m'' + 3) - 3) <
               ((if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) + 1) *
               ((if (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3) then 2 * q + 1 else 2 * q) + 1)
        by_cases hle : (2 * q + 1) * (2 * q + 1) ≤ 2 ^ (2 * (m'' + 3) - 3)
        · simp only [hle, ↓reduceIte]
          have hlt := Nat.lt_of_le_of_ne hle (hne (2 * q + 1))
          have hhi2 : 2 ^ (2 * (m'' + 3) - 3) < (2 * q + 2) * (2 * q + 2) := by
            rw [h4, hsq_2q2]; omega
          exact ⟨hlt, hhi2⟩
        · simp only [hle, ↓reduceIte]
          have hlo2 : (2 * q) * (2 * q) < 2 ^ (2 * (m'' + 3) - 3) := by
            rw [h4, hsq_2q]; omega
          exact ⟨hlo2, by omega⟩

/-- Verification that `parsevalBalPeak m` IS the exact balanced Parseval peak for ALL `m ≥ 2`! -/
theorem parsevalBalPeak_exact {m : Nat} (hm : 2 ≤ m) :
    ((2 : Int) ^ (2 * m + 1) - 1) * ((parsevalBalPeak m - 4) * (parsevalBalPeak m - 4)) <
      (2 : Int) ^ (2 * (2 * m + 1)) ∧
    (2 : Int) ^ (2 * (2 * m + 1)) ≤
      ((2 : Int) ^ (2 * m + 1) - 1) * (parsevalBalPeak m * parsevalBalPeak m) := by
  obtain ⟨hlo, hhi⟩ := sqrtStep_bounds hm
  have hloI : ((sqrtStep m : Int) * (sqrtStep m : Int)) < (2 : Int) ^ (2 * m - 3) := by exact_mod_cast hlo
  have hhiI : (2 : Int) ^ (2 * m - 3) < ((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1) := by
    exact_mod_cast hhi
  have h16 : (16 : Int) * (2 : Int) ^ (2 * m - 3) = (2 : Int) ^ (2 * m + 1) := by
    have : 2 * m + 1 = 4 + (2 * m - 3) := by omega
    rw [this, int_pow_add]; rfl
  have hsq2 : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hposN : (0 : Int) < (2 : Int) ^ (2 * m + 1) := two_pow_pos (2 * m + 1)
  have hNge16 : (16 : Int) ≤ (2 : Int) ^ (2 * m + 1) := by
    rw [← h16]; have := two_pow_pos (2 * m - 3); omega
  constructor
  · have heq : (parsevalBalPeak m - 4) * (parsevalBalPeak m - 4) =
        16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) := by
      unfold parsevalBalPeak
      have hsub : 4 * ((sqrtStep m : Int) + 1) - 4 = 4 * (sqrtStep m : Int) := by omega
      rw [hsub, Int.mul_assoc, Int.mul_left_comm (sqrtStep m : Int) 4, ← Int.mul_assoc]; rfl
    rw [heq, hsq2]
    have hltN : 16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) < (2 : Int) ^ (2 * m + 1) := by omega
    have hnn : 0 ≤ 16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) :=
      Int.mul_nonneg (by decide) (int_sq_nonneg _)
    have m1 := Int.mul_le_mul_of_nonneg_right
      (show (2 : Int) ^ (2 * m + 1) - 1 ≤ (2 : Int) ^ (2 * m + 1) by omega) hnn
    have m2 := Int.mul_lt_mul_of_pos_left hltN hposN
    omega
  · have heq : parsevalBalPeak m * parsevalBalPeak m =
        16 * (((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1)) := by
      unfold parsevalBalPeak
      rw [Int.mul_assoc, Int.mul_left_comm ((sqrtStep m : Int) + 1) 4, ← Int.mul_assoc]; rfl
    rw [heq, hsq2]
    have hge : (2 : Int) ^ (2 * m + 1) + 16 ≤ 16 * (((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1)) := by omega
    have m1 := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ (2 : Int) ^ (2 * m + 1) - 1)
    have hexp : ((2 : Int) ^ (2 * m + 1) - 1) * ((2 : Int) ^ (2 * m + 1) + 16) =
        (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) + 15 * (2 : Int) ^ (2 * m + 1) - 16 := by
      simp only [Int.sub_mul, Int.mul_add, Int.one_mul]
      rw [Int.mul_comm ((2 : Int) ^ (2 * m + 1)) 16]; omega
    omega

/-- Pure-`Nat` irrationality of `√2`: `sqrtStep` has infinitely many `01` transitions! -/
theorem exists_transition_01 (M : Nat) :
    ∃ m : Nat, M ≤ m ∧ 3 ≤ m ∧ sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) = 2 * sqrtStep m + 1 := by
  let M0 : Nat := if M ≤ 3 then 3 else M
  have hlin : ∀ u : Nat, u < 2 ^ u := by
    intro u; induction u with
    | zero => decide
    | succ u ih => rw [Nat.pow_succ]; omega
  -- Claim 1: cannot stay all-zeros forever from any base!
  have h_exists_one : ∀ base : Nat, 2 ≤ base →
      ∃ k : Nat, base ≤ k ∧ sqrtStep (k + 1) = 2 * sqrtStep k + 1 := by
    intro base hbase
    apply Classical.byContradiction; intro hno
    have hall0 : ∀ t : Nat, sqrtStep (base + t) = 2 ^ t * sqrtStep base := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        have hrec := sqrtStep_succ (show 2 ≤ base + t by omega)
        have hnot1 : sqrtStep (base + t + 1) ≠ 2 * sqrtStep (base + t) + 1 :=
          fun h1 => hno ⟨base + t, by omega, h1⟩
        have h0 : sqrtStep (base + t + 1) = 2 * sqrtStep (base + t) := by omega
        have : base + (t + 1) = base + t + 1 := by omega
        rw [this, h0, ih, Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    let t : Nat := 2 * sqrtStep base + 2
    have h2t_gt : 2 * sqrtStep base + 1 < 2 ^ t := by
      have h1 := hlin (2 * sqrtStep base + 2)
      change 2 * sqrtStep base + 1 < 2 ^ (2 * sqrtStep base + 2)
      omega
    obtain ⟨hlo_b, _⟩ := sqrtStep_bounds hbase
    obtain ⟨_, hhi_t⟩ := sqrtStep_bounds (show 2 ≤ base + t by omega)
    have hpow_eq : 2 ^ (2 * (base + t) - 3) = (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) := by
      have : 2 * (base + t) - 3 = (t + t) + (2 * base - 3) := by omega
      rw [this, Nat.pow_add, Nat.pow_add]
    rw [hall0 t, hpow_eq] at hhi_t
    have hgap : sqrtStep base * sqrtStep base + 1 ≤ 2 ^ (2 * base - 3) := hlo_b
    have hmul : (2 ^ t * 2 ^ t) * (sqrtStep base * sqrtStep base) + (2 ^ t * 2 ^ t) ≤
        (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) := by
      have := Nat.mul_le_mul_left (2 ^ t * 2 ^ t) hgap
      rwa [Nat.mul_add, Nat.mul_one] at this
    have hexp : (2 ^ t * sqrtStep base + 1) * (2 ^ t * sqrtStep base + 1) =
        (2 ^ t * 2 ^ t) * (sqrtStep base * sqrtStep base) + 2 ^ t * (2 * sqrtStep base) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have hsq : 2 ^ t * sqrtStep base * (2 ^ t * sqrtStep base) =
          2 ^ t * 2 ^ t * (sqrtStep base * sqrtStep base) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (sqrtStep base) (2 ^ t), ← Nat.mul_assoc]
      have hmid : 2 ^ t * sqrtStep base + 2 ^ t * sqrtStep base = 2 ^ t * (2 * sqrtStep base) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [hsq]; omega
    have h2t_pos : 1 ≤ 2 ^ t := nat_two_pow_pos t
    have hdom : 2 ^ t * (2 * sqrtStep base) + 1 < 2 ^ t * 2 ^ t := by
      have h1 : 2 ^ t * (2 * sqrtStep base + 1) < 2 ^ t * 2 ^ t :=
        Nat.mul_lt_mul_of_pos_left h2t_gt (by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    omega
  -- Claim 2: cannot stay all-ones forever from any base!
  have h_exists_zero : ∀ base : Nat, 2 ≤ base →
      ∃ k : Nat, base ≤ k ∧ sqrtStep (k + 1) = 2 * sqrtStep k := by
    intro base hbase
    apply Classical.byContradiction; intro hno
    have hall1 : ∀ t : Nat, sqrtStep (base + t) + 1 = 2 ^ t * (sqrtStep base + 1) := by
      intro t; induction t with
      | zero => simp
      | succ t ih =>
        have hrec := sqrtStep_succ (show 2 ≤ base + t by omega)
        have hnot0 : sqrtStep (base + t + 1) ≠ 2 * sqrtStep (base + t) :=
          fun h0 => hno ⟨base + t, by omega, h0⟩
        have h1 : sqrtStep (base + t + 1) = 2 * sqrtStep (base + t) + 1 := by omega
        have : base + (t + 1) = base + t + 1 := by omega
        rw [this, h1, Nat.pow_succ]
        have : 2 * sqrtStep (base + t) + 1 + 1 = 2 * (sqrtStep (base + t) + 1) := by omega
        rw [this, ih, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc]
    let t : Nat := 2 * (sqrtStep base + 1) + 2
    have h2t_gt : 2 * (sqrtStep base + 1) < 2 ^ t := by
      have h1 := hlin (2 * (sqrtStep base + 1) + 2)
      change 2 * (sqrtStep base + 1) < 2 ^ (2 * (sqrtStep base + 1) + 2)
      omega
    obtain ⟨_, hhi_b⟩ := sqrtStep_bounds hbase
    obtain ⟨hlo_t, _⟩ := sqrtStep_bounds (show 2 ≤ base + t by omega)
    have hpow_eq : 2 ^ (2 * (base + t) - 3) = (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) := by
      have : 2 * (base + t) - 3 = (t + t) + (2 * base - 3) := by omega
      rw [this, Nat.pow_add, Nat.pow_add]
    have hq1 := hall1 t
    have hgap : 2 ^ (2 * base - 3) + 1 ≤ (sqrtStep base + 1) * (sqrtStep base + 1) := hhi_b
    have hmul : (2 ^ t * 2 ^ t) * 2 ^ (2 * base - 3) + 2 ^ t * 2 ^ t ≤
        (2 ^ t * 2 ^ t) * ((sqrtStep base + 1) * (sqrtStep base + 1)) := by
      have := Nat.mul_le_mul_left (2 ^ t * 2 ^ t) hgap
      rwa [Nat.mul_add, Nat.mul_one] at this
    have hsq_eq : (sqrtStep (base + t) + 1) * (sqrtStep (base + t) + 1) =
        (2 ^ t * 2 ^ t) * ((sqrtStep base + 1) * (sqrtStep base + 1)) := by
      rw [hq1, Nat.mul_assoc, Nat.mul_left_comm (sqrtStep base + 1) (2 ^ t), ← Nat.mul_assoc]
    have hexp : (sqrtStep (base + t) + 1) * (sqrtStep (base + t) + 1) =
        sqrtStep (base + t) * sqrtStep (base + t) + 2 * sqrtStep (base + t) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hle_2q : 2 * sqrtStep (base + t) + 1 < 2 ^ t * (2 * (sqrtStep base + 1)) := by
      have : 2 * (sqrtStep (base + t) + 1) = 2 ^ t * (2 * (sqrtStep base + 1)) := by
        rw [hq1, Nat.mul_left_comm]
      omega
    have h2t_pos : 1 ≤ 2 ^ t := nat_two_pow_pos t
    have hdom : 2 ^ t * (2 * (sqrtStep base + 1)) < 2 ^ t * 2 ^ t :=
      Nat.mul_lt_mul_of_pos_left h2t_gt (by omega)
    rw [hpow_eq] at hlo_t
    omega
  -- Find a zero step `k0 ≥ M0`, then walk backwards from first one step `k1 ≥ k0 + 1`!
  have hM0_3 : 3 ≤ M0 := by dsimp only [M0]; split <;> omega
  have hM0_M : M ≤ M0 := by dsimp only [M0]; split <;> omega
  obtain ⟨k0, hk0_ge, hk0_zero⟩ := h_exists_zero M0 (by omega)
  obtain ⟨k1, hk1_ge, hk1_one⟩ := h_exists_one (k0 + 1) (by omega)
  have hwalk : ∀ d : Nat,
      sqrtStep (k0 + 1 + d + 1) = 2 * sqrtStep (k0 + 1 + d) + 1 →
      ∃ j : Nat, j ≤ d ∧ sqrtStep (k0 + 1 + j) % 2 = 0 ∧
        sqrtStep (k0 + 1 + j + 1) = 2 * sqrtStep (k0 + 1 + j) + 1 := by
    intro d; induction d with
    | zero =>
      intro h1
      refine ⟨0, Nat.le_refl 0, ?_, h1⟩
      have : k0 + 1 + 0 = k0 + 1 := by omega
      rw [this, hk0_zero]; omega
    | succ d' ih =>
      intro h1
      by_cases hev : sqrtStep (k0 + 1 + (d' + 1)) % 2 = 0
      · exact ⟨d' + 1, Nat.le_refl _, hev, h1⟩
      · have hrec := sqrtStep_succ (show 2 ≤ k0 + 1 + d' by omega)
        have hprev : sqrtStep (k0 + 1 + d' + 1) = 2 * sqrtStep (k0 + 1 + d') + 1 := by
          have : k0 + 1 + (d' + 1) = k0 + 1 + d' + 1 := by omega
          rw [this] at hev
          rcases hrec with h0 | h1'
          · rw [h0] at hev; omega
          · exact h1'
        obtain ⟨j, hjle, hjev, hj1⟩ := ih hprev
        exact ⟨j, by omega, hjev, hj1⟩
  obtain ⟨j, _, hjev, hj1⟩ := hwalk (k1 - (k0 + 1)) (by
    have : k0 + 1 + (k1 - (k0 + 1)) = k1 := by omega
    rw [this]; exact hk1_one)
  refine ⟨k0 + 1 + j, by omega, by omega, hjev, hj1⟩

theorem sq_ne_two_pow_sub_one {m : Nat} (hm : 3 ≤ m) (x : Int) :
    x * x ≠ (2 : Int) ^ (2 * m - 1) - 1 := by
  have h4 : (4 : Int) ∣ (2 : Int) ^ (2 * m - 1) := by
    have : 2 * m - 1 = 2 + (2 * m - 3) := by omega
    rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (2 * m - 3), rfl⟩
  obtain ⟨t, ht⟩ := h4
  intro heq
  have hmod : (x * x) % 4 = (x % 4) * (x % 4) % 4 := Int.mul_emod x x 4
  have hcases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hsqmod : (x * x) % 4 = 0 ∨ (x * x) % 4 = 1 := by
    rw [hmod]
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  have hrhs : ((2 : Int) ^ (2 * m - 1) - 1) % 4 = 3 := by rw [ht]; omega
  rw [heq] at hsqmod
  omega

/-- Shared arithmetic core for `01` transitions: gives BOTH the unconstrained AND balanced `k = 2` inequalities! -/
theorem transition_01_bounds {m : Nat} (hm3 : 3 ≤ m)
    (hev : sqrtStep m % 2 = 0) (h1 : sqrtStep (m + 1) = 2 * sqrtStep m + 1) :
    let B := parsevalBalPeak m
    let q : Int := (sqrtStep m / 2 : Nat)
    (0 ≤ q) ∧
    (B = (2 : Int) ^ 2 * (2 * q + 1)) ∧
    ((B - 2) * (B - 2) + 4 < (2 : Int) ^ (2 * m + 1)) ∧
    (((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (2 - 1))) * (B * B) +
     (2 : Int) ^ (2 * m + 1 - (2 - 1)) * ((B - (2 : Int) ^ 2) * (B - (2 : Int) ^ 2)) <
     (2 : Int) ^ (2 * (2 * m + 1))) := by
  intro B q
  have hqnn : 0 ≤ q := Int.ofNat_zero_le _
  have hB : B = (2 : Int) ^ 2 * (2 * q + 1) := by
    dsimp only [B, parsevalBalPeak, q]
    have hq_eq : sqrtStep m = 2 * (sqrtStep m / 2) := by omega
    have hqI : (sqrtStep m : Int) = 2 * (sqrtStep m / 2 : Nat) := by exact_mod_cast hq_eq
    omega
  obtain ⟨hlo', _⟩ := sqrtStep_bounds (show 2 ≤ m + 1 by omega)
  rw [h1] at hlo'
  have hpow_eq : 2 * (m + 1) - 3 = 2 * m - 1 := by omega
  rw [hpow_eq] at hlo'
  have hloI : ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) < (2 : Int) ^ (2 * m - 1) := by
    exact_mod_cast hlo'
  have hne := sq_ne_two_pow_sub_one hm3 (2 * (sqrtStep m : Int) + 1)
  have hstrict : (2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1) + 1 < (2 : Int) ^ (2 * m - 1) := by
    omega
  have hBsub2 : B - 2 = 2 * (2 * (sqrtStep m : Int) + 1) := by
    dsimp only [B, parsevalBalPeak]; omega
  have h4pow : 4 * (2 : Int) ^ (2 * m - 1) = (2 : Int) ^ (2 * m + 1) := by
    have : 2 * m + 1 = 2 + (2 * m - 1) := by omega
    rw [this, int_pow_add]; rfl
  have hB2_lt : (B - 2) * (B - 2) + 4 < (2 : Int) ^ (2 * m + 1) := by
    rw [hBsub2]
    have hsq4 : (2 * (2 * (sqrtStep m : Int) + 1)) * (2 * (2 * (sqrtStep m : Int) + 1)) =
        4 * ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (2 * (sqrtStep m : Int) + 1) 2, ← Int.mul_assoc]; rfl
    rw [hsq4]; omega
  have hEk : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (2 - 1))) * (B * B) +
      (2 : Int) ^ (2 * m + 1 - (2 - 1)) * ((B - (2 : Int) ^ 2) * (B - (2 : Int) ^ 2)) <
      (2 : Int) ^ (2 * (2 * m + 1)) := by
    have hidx : 2 * m + 1 - (2 - 1) = 2 * m := by omega
    rw [hidx]
    have h2n : (2 : Int) ^ (2 * m + 1) = 2 * (2 : Int) ^ (2 * m) := by rw [Int.pow_succ, Int.mul_comm]
    have hsq2 : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
      rw [← int_pow_add]; congr 1; omega
    have hident : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m)) * (B * B) +
        (2 : Int) ^ (2 * m) * ((B - 4) * (B - 4)) =
        (2 : Int) ^ (2 * m + 1) * ((B - 2) * (B - 2) + 4) := by
      have h1 : (B - 4) * (B - 4) = B * B - 8 * B + 16 := by rw [sq_sub_expand]; omega
      have h2 : (B - 2) * (B - 2) + 4 = B * B - 4 * B + 8 := by rw [sq_sub_expand]; omega
      rw [h2n, h1, h2]
      have hsub : 2 * (2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m) = (2 : Int) ^ (2 * m) := by omega
      rw [hsub, ← Int.mul_add, Int.mul_comm 2 ((2 : Int) ^ (2 * m)), Int.mul_assoc]
      congr 1; omega
    change ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m)) * (B * B) +
        (2 : Int) ^ (2 * m) * ((B - 4) * (B - 4)) < (2 : Int) ^ (2 * (2 * m + 1))
    rw [hident, hsq2]
    exact Int.mul_lt_mul_of_pos_left hB2_lt (two_pow_pos (2 * m + 1))
  exact ⟨hqnn, hB, hB2_lt, hEk⟩

/-- **UNCONDITIONAL INFINITE-FAMILY THEOREM 1 (`infinitely_many_odd_beat_balanced_parseval`):**
    For EVERY `M : Nat`, there exists an ODD dimension `n = 2m + 1 ≥ M` such that
    NO balanced `n`-variable Boolean function achieves the classical balanced Parseval
    nonlinearity ceiling `parsevalBalNL m` (equivalently `nl_bal(2m+1) ≤ parsevalBalNL m - 2`)! -/
theorem infinitely_many_odd_beat_balanced_parseval (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ¬ ∃ F : Vec (2 * m + 1) → Bool,
          isBalanced (2 * m + 1) F ∧ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) := by
  obtain ⟨m, hmM, hm3, hev, h1⟩ := exists_transition_01 M
  refine ⟨m, by omega, hm3, ?_⟩
  obtain ⟨hqnn, hB, _, hEk_unc⟩ := transition_01_bounds hm3 hev h1
  have hEk : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (2 - 1))) *
             (parsevalBalPeak m * parsevalBalPeak m) +
             ((2 : Int) ^ (2 * m + 1 - (2 - 1)) - 1) *
             ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) <
             (2 : Int) ^ (2 * (2 * m + 1)) := by
    have hnn := int_sq_nonneg (parsevalBalPeak m - (2 : Int) ^ 2)
    have hsub : ((2 : Int) ^ (2 * m + 1 - (2 - 1)) - 1) *
        ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) =
        (2 : Int) ^ (2 * m + 1 - (2 - 1)) *
        ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) -
        ((parsevalBalPeak m - (2 : Int) ^ 2) * (parsevalBalPeak m - (2 : Int) ^ 2)) := by
      rw [Int.sub_mul, Int.one_mul]
    omega
  have hhd : (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ parsevalBalPeak m := by
    unfold parsevalBalNL parsevalBalPeak
    rw [Int.pow_succ]; omega
  exact balanced_tierA_no_nl (n := 2 * m + 1) (k := 2) (by decide) (by omega)
    (parsevalBalPeak m) (sqrtStep m / 2 : Nat) hqnn hB hEk (parsevalBalNL m) hhd

/-- **UNCONDITIONAL INFINITE-FAMILY THEOREM 2 (`infinitely_many_odd_unconstrained_zero_free`):**
    For EVERY `M : Nat`, there exists an ODD dimension `n = 2m + 1 ≥ M` such that
    EVERY (even UNBALANCED!) Boolean function `F : F_2^n → Bool` attaining the unconstrained
    Parseval bound `|W_F(a)| ≤ parsevalBalPeak m` MUST satisfy `W_F(a) ≡ 4 (mod 8)` for ALL `a` —
    in particular, its Walsh spectrum is completely ZERO-FREE (`∀ a, W_F(a) ≠ 0`)! -/
theorem infinitely_many_odd_unconstrained_zero_free (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ∀ F : Vec (2 * m + 1) → Bool,
        hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
        ∀ a : Vec (2 * m + 1), walshBool F a % 8 = 4 ∧ walshBool F a ≠ 0 := by
  obtain ⟨m, hmM, hm3, hev, h1⟩ := exists_transition_01 M
  refine ⟨m, by omega, hm3, ?_⟩
  intro F hnl a
  obtain ⟨hqnn, hB, hB2_lt, hEk⟩ := transition_01_bounds hm3 hev h1
  have hhd : (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ parsevalBalPeak m := by
    unfold parsevalBalNL parsevalBalPeak
    rw [Int.pow_succ]; omega
  have hres := unconstrained_exact_residue (n := 2 * m + 1) (k := 2) (by decide) (by omega)
    F (parsevalBalPeak m) (sqrtStep m / 2 : Nat) hqnn hB (by omega)
    (abs_walshBool_le_of_nl F (parsevalBalNL m) (parsevalBalPeak m) hnl hhd) hEk a
  refine ⟨hres, ?_⟩
  intro hz; rw [hz] at hres; omega

/-! ## Section 6: Concrete Kernel-Verified Odd-Dimension Corollaries (`n = 7..41`) -/

/-- `n = 7`: `nl_bal(7) ≤ 56` (beats balanced Parseval `58`, `B = 12, k = 2`). -/
theorem no_balanced_7var_nl58 :
    ¬ ∃ F : Vec 7 → Bool, isBalanced 7 F ∧ hasNonlinearityAtLeast 7 F 58 :=
  balanced_tierA_no_nl (n := 7) (k := 2) (by decide) (by decide) 12 1 (by decide)
    (by decide) (by decide) 58 (by decide)

/-- `n = 9`: `nl_bal(9) ≤ 242` (beats balanced Parseval `244`, `B = 24, k = 3`). -/
theorem no_balanced_9var_nl244 :
    ¬ ∃ F : Vec 9 → Bool, isBalanced 9 F ∧ hasNonlinearityAtLeast 9 F 244 :=
  balanced_tierA_no_nl (n := 9) (k := 3) (by decide) (by decide) 24 1 (by decide)
    (by decide) (by decide) 244 (by decide)

/-- `n = 13`: `nl_bal(13) ≤ 4048` (beats balanced Parseval `4050`, `B = 92, k = 2`). -/
theorem no_balanced_13var_nl4050 :
    ¬ ∃ F : Vec 13 → Bool, isBalanced 13 F ∧ hasNonlinearityAtLeast 13 F 4050 :=
  balanced_tierA_no_nl (n := 13) (k := 2) (by decide) (by decide) 92 11 (by decide)
    (by decide) (by decide) 4050 (by decide)

/-- `n = 17`: `nl_bal(17) ≤ 65352` (beats balanced Parseval `65354`, `B = 364, k = 2`). -/
theorem no_balanced_17var_nl65354 :
    ¬ ∃ F : Vec 17 → Bool, isBalanced 17 F ∧ hasNonlinearityAtLeast 17 F 65354 :=
  balanced_tierA_no_nl (n := 17) (k := 2) (by decide) (by decide) 364 45 (by decide)
    (by decide) (by decide) 65354 (by decide)

/-- `n = 27`: `nl_bal(27) ≤ 67103068` (beats balanced Parseval `67103070` via Tier-B `L`-descent! `B = 11588, r = 6`). -/
theorem no_balanced_27var_nl67103070 :
    ¬ ∃ F : Vec 27 → Bool, isBalanced 27 F ∧ hasNonlinearityAtLeast 27 F 67103070 :=
  balanced_tierB_no_nl (m := 26) (r := 6) (by decide) (by decide) 11584 90 (by decide)
    (by decide) (by decide) 67103070 (by decide)

/-- `n = 29`: `nl_bal(29) ≤ 268423868` (beats balanced Parseval `268423870`, `B = 23172, k = 2`). -/
theorem no_balanced_29var_nl268423870 :
    ¬ ∃ F : Vec 29 → Bool, isBalanced 29 F ∧ hasNonlinearityAtLeast 29 F 268423870 :=
  balanced_tierA_no_nl (n := 29) (k := 2) (by decide) (by decide) 23172 2896 (by decide)
    (by decide) (by decide) 268423870 (by decide)

/-- `n = 33`: `nl_bal(33) ≤ 4294920952` (beats balanced Parseval `4294920954` via Tier-B `L`-descent! `B = 92684, r = 3`). -/
theorem no_balanced_33var_nl4294920954 :
    ¬ ∃ F : Vec 33 → Bool, isBalanced 33 F ∧ hasNonlinearityAtLeast 33 F 4294920954 :=
  balanced_tierB_no_nl (m := 32) (r := 3) (by decide) (by decide) 92680 5792 (by decide)
    (by decide) (by decide) 4294920954 (by decide)

/-- `n = 35`: `nl_bal(35) ≤ 17179776500` (beats balanced Parseval `17179776502`, `B = 185364, k = 2`). -/
theorem no_balanced_35var_nl17179776502 :
    ¬ ∃ F : Vec 35 → Bool, isBalanced 35 F ∧ hasNonlinearityAtLeast 35 F 17179776502 :=
  balanced_tierA_no_nl (n := 35) (k := 2) (by decide) (by decide) 185364 23170 (by decide)
    (by decide) (by decide) 17179776502 (by decide)

/-- `n = 37`: `nl_bal(37) ≤ 68719291370` (beats balanced Parseval `68719291372`, `B = 370728, k = 3`). -/
theorem no_balanced_37var_nl68719291372 :
    ¬ ∃ F : Vec 37 → Bool, isBalanced 37 F ∧ hasNonlinearityAtLeast 37 F 68719291372 :=
  balanced_tierA_no_nl (n := 37) (k := 3) (by decide) (by decide) 370728 23170 (by decide)
    (by decide) (by decide) 68719291372 (by decide)

/-- `n = 39`: `nl_bal(39) ≤ 274877536214` (beats balanced Parseval `274877536216`, `B = 741456, k = 4`). -/
theorem no_balanced_39var_nl274877536216 :
    ¬ ∃ F : Vec 39 → Bool, isBalanced 39 F ∧ hasNonlinearityAtLeast 39 F 274877536216 :=
  balanced_tierA_no_nl (n := 39) (k := 4) (by decide) (by decide) 741456 23170 (by decide)
    (by decide) (by decide) 274877536216 (by decide)

/-- `n = 41`: `nl_bal(41) ≤ 1099510886318` (beats balanced Parseval `1099510886320`, `B = 1482912, k = 5`!). -/
theorem no_balanced_41var_nl1099510886320 :
    ¬ ∃ F : Vec 41 → Bool, isBalanced 41 F ∧ hasNonlinearityAtLeast 41 F 1099510886320 :=
  balanced_tierA_no_nl (n := 41) (k := 5) (by decide) (by decide) 1482912 23170 (by decide)
    (by decide) (by decide) 1099510886320 (by decide)

/-! ## Section 7 (v3): Exact Coverage of the Two Cascades -/

/-- Tier-A energy, polynomial form (`N = T s'`, `s = 2 s'`). -/
theorem energyA_bal_poly (T s B : Int) :
    (T * s - T) * (B * B) + (T - 1) * ((B - 2 * s) * (B - 2 * s)) =
    T * s * (B * B - 4 * B + 4 * s) - (B - 2 * s) * (B - 2 * s) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

theorem energyA_unc_poly (T s B : Int) :
    (T * s - T) * (B * B) + T * ((B - 2 * s) * (B - 2 * s)) =
    T * s * (B * B - 4 * B + 4 * s) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

/-- Tier-B energy, polynomial form (`2^M = T s'`, `s = 2 s'`, `N = 2 T s'`). -/
theorem energyB_poly (T s B : Int) :
    T * s * ((B + 4) * (B + 4)) + (T * s - T) * (B * B) + (T - 1) * ((B - 2 * s) * (B - 2 * s)) =
    2 * (T * s) * ((B + 1) * (B + 1) + 7 + 2 * s) - (B - 2 * s) * (B - 2 * s) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
    Int.mul_one, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  simp only [← Int.mul_assoc]
  omega

/-- `p^2 < 2^(2m-3)` iff `p ≤ sqrtStep m`. -/
theorem sq_lt_iff_le_sqrtStep {m : Nat} (hm : 2 ≤ m) (p : Nat) :
    p * p < 2 ^ (2 * m - 3) ↔ p ≤ sqrtStep m := by
  obtain ⟨hlo, hhi⟩ := sqrtStep_bounds hm
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hlt
    have : (sqrtStep m + 1) * (sqrtStep m + 1) ≤ p * p := Nat.mul_le_mul hlt hlt
    omega
  · intro h
    have : p * p ≤ sqrtStep m * sqrtStep m := Nat.mul_le_mul h h
    omega

theorem sqrtStep_succ_eq {m : Nat} (hm : 2 ≤ m) :
    sqrtStep (m + 1) = 2 * sqrtStep m + sqrtStep (m + 1) % 2 := by
  rcases sqrtStep_succ hm with h | h <;> omega

theorem cast_sq_lt (p e : Nat) :
    p * p < 2 ^ e ↔ (p : Int) * (p : Int) < (2 : Int) ^ e := by
  constructor <;> intro h <;> exact_mod_cast h

/-- Tier-A digit link: `(P - 2)^2 < 2^(2m+1)` iff the bit `b_(m+1)` is `1`. -/
theorem digitA {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 2) * (parsevalBalPeak m - 2) < (2 : Int) ^ (2 * m + 1) ↔
    sqrtStep (m + 1) % 2 = 1 := by
  have hS := sqrtStep_succ_eq (m := m) (by omega)
  have hiff := sq_lt_iff_le_sqrtStep (m := m + 1) (by omega) (2 * sqrtStep m + 1)
  have hidx : 2 * (m + 1) - 3 = 2 * m - 1 := by omega
  rw [hidx, cast_sq_lt] at hiff
  have hP : parsevalBalPeak m - 2 = 2 * (2 * (sqrtStep m : Int) + 1) := by
    unfold parsevalBalPeak; omega
  have h4 : (2 : Int) ^ (2 * m + 1) = 4 * (2 : Int) ^ (2 * m - 1) := by
    have : 2 * m + 1 = 2 + (2 * m - 1) := by omega
    rw [this, int_pow_add]; rfl
  have hsq : (2 * (2 * (sqrtStep m : Int) + 1)) * (2 * (2 * (sqrtStep m : Int) + 1)) =
      4 * ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (2 * (sqrtStep m : Int) + 1) 2, ← Int.mul_assoc]; rfl
  rw [hP, hsq, h4]
  have hcast : ((2 * sqrtStep m + 1 : Nat) : Int) = 2 * (sqrtStep m : Int) + 1 := by push_cast; rfl
  rw [hcast] at hiff
  constructor
  · intro h; have := hiff.mp (by omega); omega
  · intro h; have := hiff.mpr (by omega); omega

/-- Tier-B digit link: `(P - 3)^2 < 2^(2m+1)` iff `b_(m+1) = 1` or `b_(m+2) = 1`. -/
theorem digitB {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 3) * (parsevalBalPeak m - 3) < (2 : Int) ^ (2 * m + 1) ↔
    (sqrtStep (m + 1) % 2 = 1 ∨ sqrtStep (m + 2) % 2 = 1) := by
  have hS1 := sqrtStep_succ_eq (m := m) (by omega)
  have hS2 : sqrtStep (m + 2) = 2 * sqrtStep (m + 1) + sqrtStep (m + 2) % 2 :=
    sqrtStep_succ_eq (m := m + 1) (by omega)
  have hiff := sq_lt_iff_le_sqrtStep (m := m + 2) (by omega) (4 * sqrtStep m + 1)
  have hidx : 2 * (m + 2) - 3 = 2 * m + 1 := by omega
  rw [hidx, cast_sq_lt] at hiff
  have hP : parsevalBalPeak m - 3 = 4 * (sqrtStep m : Int) + 1 := by
    unfold parsevalBalPeak; omega
  have hcast : ((4 * sqrtStep m + 1 : Nat) : Int) = 4 * (sqrtStep m : Int) + 1 := by push_cast; rfl
  rw [hcast] at hiff
  rw [hP]
  constructor
  · intro h; have := hiff.mp h; omega
  · intro h; exact hiff.mpr (by omega)

/-- Facts about the balanced peak `P = 4 (sqrtStep m + 1)` and `N = 2^(2m+1)`. -/
theorem peak_facts {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 4) * (parsevalBalPeak m - 4) < (2 : Int) ^ (2 * m + 1) ∧
    (2 : Int) ^ (2 * m + 1) < parsevalBalPeak m * parsevalBalPeak m ∧
    parsevalBalPeak m ≤ (2 : Int) ^ (m + 1) ∧ 2 ≤ sqrtStep m := by
  obtain ⟨hlo, hhi⟩ := sqrtStep_bounds (m := m) (by omega)
  rw [cast_sq_lt] at hlo
  have hhiI : (2 : Int) ^ (2 * m - 3) < ((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1) := by
    exact_mod_cast hhi
  have h16 : (2 : Int) ^ (2 * m + 1) = 16 * (2 : Int) ^ (2 * m - 3) := by
    have : 2 * m + 1 = 4 + (2 * m - 3) := by omega
    rw [this, int_pow_add]; rfl
  have e1 : (parsevalBalPeak m - 4) * (parsevalBalPeak m - 4) =
      16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) := by
    have : parsevalBalPeak m - 4 = 4 * (sqrtStep m : Int) := by unfold parsevalBalPeak; omega
    rw [this, Int.mul_assoc, Int.mul_left_comm (sqrtStep m : Int) 4, ← Int.mul_assoc]; rfl
  have e2 : parsevalBalPeak m * parsevalBalPeak m =
      16 * (((sqrtStep m : Int) + 1) * ((sqrtStep m : Int) + 1)) := by
    unfold parsevalBalPeak
    rw [Int.mul_assoc, Int.mul_left_comm ((sqrtStep m : Int) + 1) 4, ← Int.mul_assoc]; rfl
  -- S + 1 ≤ 2^(m-1)
  have hS : sqrtStep m + 1 ≤ 2 ^ (m - 1) := by
    apply Nat.le_of_not_lt
    intro hlt
    have hge : 2 ^ (m - 1) ≤ sqrtStep m := by omega
    have hsq : 2 ^ (m - 1) * 2 ^ (m - 1) ≤ sqrtStep m * sqrtStep m := Nat.mul_le_mul hge hge
    have hpw : 2 ^ (m - 1) * 2 ^ (m - 1) = 2 * 2 ^ (2 * m - 3) := by
      rw [← Nat.pow_add]
      have : m - 1 + (m - 1) = (2 * m - 3) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hlo' : sqrtStep m * sqrtStep m < 2 ^ (2 * m - 3) := by exact_mod_cast hlo
    omega
  have hSI : (sqrtStep m : Int) + 1 ≤ (2 : Int) ^ (m - 1) := by exact_mod_cast hS
  have h4 : (2 : Int) ^ (m + 1) = 4 * (2 : Int) ^ (m - 1) := by
    have : m + 1 = 2 + (m - 1) := by omega
    rw [this, int_pow_add]; rfl
  have h8 : 8 ≤ 2 ^ (2 * m - 3) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 3 ≤ 2 * m - 3 by omega)
    simpa using this
  have hS2 : 2 ≤ sqrtStep m := by
    apply Nat.le_of_not_lt
    intro hlt
    have : (sqrtStep m + 1) * (sqrtStep m + 1) ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ⟨by rw [e1, h16]; omega, by rw [e2, h16]; omega, ?_, hS2⟩
  unfold parsevalBalPeak; rw [h4]; omega

theorem sq_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul hab hab ha (Int.le_trans ha hab)

/-- Tier-A gap: `2^n - (B - 2)^2 ≡ -4 (mod 4 s)`, so a positive gap is at least `4 s - 4`. -/
theorem tierA_gap {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (B q : Int)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hpos : (B - 2) * (B - 2) < (2 : Int) ^ n) :
    (B - 2) * (B - 2) + 4 * (2 : Int) ^ k - 4 ≤ (2 : Int) ^ n := by
  have hs : (2 : Int) ^ k = 4 * (2 : Int) ^ (k - 2) := by
    have : k = 2 + (k - 2) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN : (2 : Int) ^ n = 16 * ((2 : Int) ^ (k - 2) * (2 : Int) ^ (n - k - 2)) := by
    have : n = 4 + ((k - 2) + (n - k - 2)) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add, int_pow_add]; rfl
  have htpos : 0 < (2 : Int) ^ (k - 2) := two_pow_pos _
  generalize (2 : Int) ^ (k - 2) = t at hs hN htpos
  generalize (2 : Int) ^ (n - k - 2) = M at hN
  rw [hs] at hB ⊢; rw [hN] at hpos ⊢; subst hB
  have hexp : (4 * t * (2 * q + 1) - 2) * (4 * t * (2 * q + 1) - 2) =
      16 * (t * (t * (2 * q + 1) * (2 * q + 1) - (2 * q + 1))) + 4 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    simp only [← Int.mul_assoc]
    omega
  rw [hexp] at hpos ⊢
  generalize t * (2 * q + 1) * (2 * q + 1) - (2 * q + 1) = w at hpos ⊢
  have e : t * M - t * w = t * (M - w) := (Int.mul_sub t M w).symm
  have h1 : 1 ≤ M - w := by
    apply Int.not_lt.mp
    intro hlt
    have := Int.mul_le_mul_of_nonneg_left (show M - w ≤ 0 by omega) (Int.le_of_lt htpos)
    rw [Int.mul_zero] at this
    omega
  have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt htpos)
  rw [Int.mul_one] at this
  omega

/-- Tier-B gap: `2^n - (B' + 1)^2 ≡ -1 (mod 2 s)`, so a positive gap is at least `2 s - 1`. -/
theorem tierB_gap {n r : Nat} (hr1 : 1 ≤ r) (hrn : r + 1 ≤ n) (B q : Int)
    (hB : B = (2 : Int) ^ r * (2 * q + 1))
    (hpos : (B + 1) * (B + 1) < (2 : Int) ^ n) :
    (B + 1) * (B + 1) + 2 * (2 : Int) ^ r - 1 ≤ (2 : Int) ^ n := by
  have hs : (2 : Int) ^ r = 2 * (2 : Int) ^ (r - 1) := by
    have : r = 1 + (r - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN : (2 : Int) ^ n = 4 * ((2 : Int) ^ (r - 1) * (2 : Int) ^ (n - r - 1)) := by
    have : n = 2 + ((r - 1) + (n - r - 1)) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add, int_pow_add]; rfl
  have htpos : 0 < (2 : Int) ^ (r - 1) := two_pow_pos _
  generalize (2 : Int) ^ (r - 1) = t at hs hN htpos
  generalize (2 : Int) ^ (n - r - 1) = M at hN
  rw [hs] at hB ⊢; rw [hN] at hpos ⊢; subst hB
  have hexp : (2 * t * (2 * q + 1) + 1) * (2 * t * (2 * q + 1) + 1) =
      4 * (t * (t * (2 * q + 1) * (2 * q + 1) + (2 * q + 1))) + 1 := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    simp only [← Int.mul_assoc]
    omega
  rw [hexp] at hpos ⊢
  generalize t * (2 * q + 1) * (2 * q + 1) + (2 * q + 1) = w at hpos ⊢
  have e : t * M - t * w = t * (M - w) := (Int.mul_sub t M w).symm
  have h1 : 1 ≤ M - w := by
    apply Int.not_lt.mp
    intro hlt
    have := Int.mul_le_mul_of_nonneg_left (show M - w ≤ 0 by omega) (Int.le_of_lt htpos)
    rw [Int.mul_zero] at this
    omega
  have := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt htpos)
  rw [Int.mul_one] at this
  omega

theorem two_pow_odd_mod3 : ∀ m : Nat, (2 : Int) ^ (2 * m + 1) % 3 = 2
  | 0 => by decide
  | m + 1 => by
    have h := two_pow_odd_mod3 m
    have : 2 * (m + 1) + 1 = 2 + (2 * m + 1) := by omega
    rw [this, int_pow_add]
    change (4 * (2 : Int) ^ (2 * m + 1)) % 3 = 2
    omega

theorem sq_mod3 (x : Int) : (x * x) % 3 = 0 ∨ (x * x) % 3 = 1 := by
  have hmod : (x * x) % 3 = (x % 3) * (x % 3) % 3 := Int.mul_emod x x 3
  have hcases : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rw [hmod]
  rcases hcases with h | h | h <;> rw [h] <;> decide

theorem peakA_ne {m : Nat} (hm : 3 ≤ m) :
    (parsevalBalPeak m - 2) * (parsevalBalPeak m - 2) ≠ (2 : Int) ^ (2 * m + 1) := by
  intro h
  have hP : parsevalBalPeak m - 2 = 2 * (2 * (sqrtStep m : Int) + 1) := by
    unfold parsevalBalPeak; omega
  have h4 : (2 : Int) ^ (2 * m + 1) = 4 * (2 : Int) ^ (2 * (m - 1) + 1) := by
    have : 2 * m + 1 = 2 + (2 * (m - 1) + 1) := by omega
    rw [this, int_pow_add]; rfl
  have hsq : (2 * (2 * (sqrtStep m : Int) + 1)) * (2 * (2 * (sqrtStep m : Int) + 1)) =
      4 * ((2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (2 * (sqrtStep m : Int) + 1) 2, ← Int.mul_assoc]; rfl
  rw [hP, hsq, h4] at h
  have h' : (2 * (sqrtStep m : Int) + 1) * (2 * (sqrtStep m : Int) + 1) = (2 : Int) ^ (2 * (m - 1) + 1) := by
    omega
  have hN : (2 * sqrtStep m + 1) * (2 * sqrtStep m + 1) = 2 ^ (2 * (m - 1) + 1) := by exact_mod_cast h'
  exact odd_two_pow_ne_sq (m - 1) _ hN

theorem peakB_ne {m : Nat} :
    (parsevalBalPeak m - 3) * (parsevalBalPeak m - 3) ≠ (2 : Int) ^ (2 * m + 1) := by
  intro h
  have hP : parsevalBalPeak m - 3 = ((4 * sqrtStep m + 1 : Nat) : Int) := by
    unfold parsevalBalPeak; push_cast; omega
  rw [hP] at h
  have hN : (4 * sqrtStep m + 1) * (4 * sqrtStep m + 1) = 2 ^ (2 * m + 1) := by exact_mod_cast h
  exact odd_two_pow_ne_sq m _ hN

theorem s_le_of_decomp {k : Nat} {B q : Int} (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1)) : (2 : Int) ^ k ≤ B := by
  have h := Int.mul_nonneg (Int.le_of_lt (two_pow_pos k)) (show 0 ≤ 2 * q by omega)
  rw [hB, Int.mul_add, Int.mul_one]; omega

theorem pow_le_imp_le {a b : Nat} (h : (2 : Int) ^ a ≤ (2 : Int) ^ b) : a ≤ b := by
  apply Nat.le_of_not_lt; intro hlt
  have := two_pow_lt_of_lt hlt; omega

theorem four_le_two_pow {k : Nat} (hk : 2 ≤ k) : (4 : Int) ≤ (2 : Int) ^ k := by
  have : k = 2 + (k - 2) := by omega
  rw [this, int_pow_add]
  have := two_pow_pos (k - 2)
  change (4 : Int) ≤ 4 * (2 : Int) ^ (k - 2); omega

/-- **Tier-A exact criterion (v3).** At the balanced peak, the balanced Tier-A energy inequality
    holds iff `(B - 2)^2 < 2^(2m+1)`, iff the bit `b_(m+1)` of `√2` is `1`. -/
theorem tierA_exact_criterion {m k : Nat} (hm : 3 ≤ m) (hk2 : 2 ≤ k) (hkn : k + 1 ≤ 2 * m + 1)
    (B q : Int) (hq : 0 ≤ q) (hBP : B = parsevalBalPeak m) (hB : B = (2 : Int) ^ k * (2 * q + 1)) :
    ((((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
       ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
       (2 : Int) ^ (2 * (2 * m + 1))) ↔
      (B - 2) * (B - 2) < (2 : Int) ^ (2 * m + 1)) ∧
    ((B - 2) * (B - 2) < (2 : Int) ^ (2 * m + 1) ↔ sqrtStep (m + 1) % 2 = 1) := by
  refine ⟨?_, by rw [hBP]; exact digitA hm⟩
  obtain ⟨hP4, _, hPle, _⟩ := peak_facts hm
  rw [← hBP] at hP4 hPle
  have hsB := s_le_of_decomp hq hB
  have hs4 := four_le_two_pow hk2
  have hkm : k ≤ m + 1 := pow_le_imp_le (Int.le_trans hsB hPle)
  have hne : (B - 2) * (B - 2) ≠ (2 : Int) ^ (2 * m + 1) := by rw [hBP]; exact peakA_ne hm
  -- energy in normal form
  have hN : (2 : Int) ^ (2 * m + 1) = (2 : Int) ^ (2 * m + 1 - (k - 1)) * (2 : Int) ^ (k - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ k = 2 * (2 : Int) ^ (k - 1) := by
    have : k = 1 + (k - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hNN : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
    rw [← int_pow_add]; congr 1; omega
  have key : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
      ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) =
      (2 : Int) ^ (2 * m + 1) * ((B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k) -
      (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) := by
    have e := energyA_bal_poly ((2 : Int) ^ (2 * m + 1 - (k - 1))) ((2 : Int) ^ (k - 1)) B
    rw [← hN, ← hs] at e
    rw [e, sq_sub_expand B 2]
    congr 2; rw [hs]; omega
  rw [key, hNN]
  have hgap_pre := tierA_gap (n := 2 * m + 1) hk2 (by omega) B q hB
  generalize hNdef : (2 : Int) ^ (2 * m + 1) = N at *
  generalize hX : (B - 2) * (B - 2) = X at *
  have hNpos : 0 < N := by rw [← hNdef]; exact two_pow_pos _
  have hsq_s : (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) < N := by
    have := sq_mono (show 0 ≤ B - (2 : Int) ^ k by omega) (show B - (2 : Int) ^ k ≤ B - 4 by omega)
    omega
  have hsq_nn := int_sq_nonneg (B - (2 : Int) ^ k)
  constructor
  · intro hE
    apply Int.not_le.mp; intro hge
    have hge' : N + 1 ≤ X := by omega
    have := Int.mul_le_mul_of_nonneg_left (show N + 5 ≤ X - 4 + 2 * (2 : Int) ^ k by omega)
      (Int.le_of_lt hNpos)
    rw [Int.mul_add] at this
    omega
  · intro hlt
    have hgap := hgap_pre hlt
    have := Int.mul_le_mul_of_nonneg_left (show X - 4 + 2 * (2 : Int) ^ k ≤ N - 8 by omega)
      (Int.le_of_lt hNpos)
    rw [Int.mul_sub] at this
    omega

/-- **Tier-B exact criterion (v3).** With `B' = P - 4` (the Tier-B shape needs `8 ∣ B'`, i.e.
    `b_m = 0`), the Tier-B energy inequality on `2m + 1` variables holds iff
    `(P - 3)^2 < 2^(2m+1)`, iff `b_(m+1) = 1` or `b_(m+2) = 1`. -/
theorem tierB_exact_criterion {m r : Nat} (hm : 3 ≤ m) (hr3 : 3 ≤ r) (hrm : r ≤ 2 * m)
    (B' q : Int) (hq : 0 ≤ q) (hBP : B' + 4 = parsevalBalPeak m)
    (hB' : B' = (2 : Int) ^ r * (2 * q + 1)) :
    (((2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
       ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
       ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
       (2 : Int) ^ (2 * (2 * m + 1))) ↔
      (B' + 1) * (B' + 1) < (2 : Int) ^ (2 * m + 1)) ∧
    ((B' + 1) * (B' + 1) < (2 : Int) ^ (2 * m + 1) ↔
      (sqrtStep (m + 1) % 2 = 1 ∨ sqrtStep (m + 2) % 2 = 1)) := by
  have hB1 : B' + 1 = parsevalBalPeak m - 3 := by omega
  refine ⟨?_, by rw [hB1]; exact digitB hm⟩
  obtain ⟨hP4, _, _, _⟩ := peak_facts hm
  have hP4' : B' * B' < (2 : Int) ^ (2 * m + 1) := by
    have : B' = parsevalBalPeak m - 4 := by omega
    rw [this]; exact hP4
  have hsB := s_le_of_decomp hq hB'
  have hs8 : (8 : Int) ≤ (2 : Int) ^ r := by
    have : r = 3 + (r - 3) := by omega
    rw [this, int_pow_add]
    have := two_pow_pos (r - 3)
    change (8 : Int) ≤ 8 * (2 : Int) ^ (r - 3); omega
  have hne : (B' + 1) * (B' + 1) ≠ (2 : Int) ^ (2 * m + 1) := by rw [hB1]; exact peakB_ne
  have hM : (2 : Int) ^ (2 * m) = (2 : Int) ^ (2 * m - (r - 1)) * (2 : Int) ^ (r - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ r = 2 * (2 : Int) ^ (r - 1) := by
    have : r = 1 + (r - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN2 : (2 : Int) ^ (2 * m + 1) = 2 * (2 : Int) ^ (2 * m) := by
    rw [Int.pow_succ, Int.mul_comm]
  have hNN : (2 : Int) ^ (2 * (2 * m + 1)) = (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) := by
    rw [← int_pow_add]; congr 1; omega
  have key : (2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
      ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
      ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) =
      (2 : Int) ^ (2 * m + 1) * ((B' + 1) * (B' + 1) + 7 + (2 : Int) ^ r) -
      (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) := by
    have e := energyB_poly ((2 : Int) ^ (2 * m - (r - 1))) ((2 : Int) ^ (r - 1)) B'
    rw [← hM, ← hs, ← hN2] at e
    rw [e]
  rw [key, hNN]
  have hgap_pre := tierB_gap (n := 2 * m + 1) (by omega) (by omega) B' q hB'
  have hmod := two_pow_odd_mod3 m
  have hsqm := sq_mod3 (B' + 1)
  generalize hNdef : (2 : Int) ^ (2 * m + 1) = N at *
  generalize hY : (B' + 1) * (B' + 1) = Y at *
  have hNpos : 0 < N := by rw [← hNdef]; exact two_pow_pos _
  have hsq_s : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) < N := by
    have := sq_mono (show 0 ≤ B' - (2 : Int) ^ r by omega) (show B' - (2 : Int) ^ r ≤ B' by omega)
    omega
  have hsq_nn := int_sq_nonneg (B' - (2 : Int) ^ r)
  constructor
  · intro hE
    apply Int.not_le.mp; intro hge
    have := Int.mul_le_mul_of_nonneg_left (show N + 16 ≤ Y + 7 + (2 : Int) ^ r by omega)
      (Int.le_of_lt hNpos)
    rw [Int.mul_add] at this
    omega
  · intro hlt
    have hgap := hgap_pre hlt
    -- `Y + 15 ≠ N` (mod 3), so for `s = 8` the gap `2s - 1 = 15` is impossible
    have h15 : Y + 15 ≠ N := by intro h; omega
    have hbound : Y + 7 + (2 : Int) ^ r ≤ N - 1 := by
      by_cases hr : r = 3
      · subst hr; change Y + 7 + 8 ≤ N - 1; change Y + 2 * 8 - 1 ≤ N at hgap; omega
      · have : (16 : Int) ≤ (2 : Int) ^ r := by
          have : r = 4 + (r - 4) := by omega
          rw [this, int_pow_add]
          have := two_pow_pos (r - 4)
          change (16 : Int) ≤ 16 * (2 : Int) ^ (r - 4); omega
        omega
    have := Int.mul_le_mul_of_nonneg_left hbound (Int.le_of_lt hNpos)
    rw [Int.mul_sub, Int.mul_one] at this
    omega

theorem energyA_key {n k : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) (B : Int) :
    ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
      ((2 : Int) ^ (n - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) =
    (2 : Int) ^ n * ((B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k) -
      (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) ∧
    ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
      (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) =
    (2 : Int) ^ n * ((B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k) := by
  have hN : (2 : Int) ^ n = (2 : Int) ^ (n - (k - 1)) * (2 : Int) ^ (k - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ k = 2 * (2 : Int) ^ (k - 1) := by
    have : k = 1 + (k - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have e1 := energyA_bal_poly ((2 : Int) ^ (n - (k - 1))) ((2 : Int) ^ (k - 1)) B
  have e2 := energyA_unc_poly ((2 : Int) ^ (n - (k - 1))) ((2 : Int) ^ (k - 1)) B
  rw [← hN, ← hs] at e1 e2
  have hx : B * B - 4 * B + 4 * (2 : Int) ^ (k - 1) = (B - 2) * (B - 2) - 4 + 2 * (2 : Int) ^ k := by
    rw [sq_sub_expand B 2, hs]; omega
  rw [hx] at e1 e2
  exact ⟨e1, e2⟩

theorem energyB_key {M r : Nat} (hr1 : 1 ≤ r) (hrM : r ≤ M + 1) (B' : Int) :
    (2 : Int) ^ M * ((B' + 4) * (B' + 4)) +
      ((2 : Int) ^ M - (2 : Int) ^ (M - (r - 1))) * (B' * B') +
      ((2 : Int) ^ (M - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) =
    (2 : Int) ^ (M + 1) * ((B' + 1) * (B' + 1) + 7 + (2 : Int) ^ r) -
      (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) := by
  have hM : (2 : Int) ^ M = (2 : Int) ^ (M - (r - 1)) * (2 : Int) ^ (r - 1) := by
    rw [← int_pow_add]; congr 1; omega
  have hs : (2 : Int) ^ r = 2 * (2 : Int) ^ (r - 1) := by
    have : r = 1 + (r - 1) := by omega
    conv => lhs; rw [this]
    rw [int_pow_add]; rfl
  have hN2 : (2 : Int) ^ (M + 1) = 2 * (2 : Int) ^ M := by rw [Int.pow_succ, Int.mul_comm]
  have e := energyB_poly ((2 : Int) ^ (M - (r - 1))) ((2 : Int) ^ (r - 1)) B'
  rw [← hM, ← hs, ← hN2] at e
  exact e

theorem two_sq_pow {n : Nat} : (2 : Int) ^ (2 * n) = (2 : Int) ^ n * (2 : Int) ^ n := by
  rw [← int_pow_add]; congr 1; omega

theorem mul_pred_succ (N : Int) : (N - 1) * (N + 1) = N * N - 1 := by
  simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega

/-- **The cascades gain at most two (v3).** No admissible peak `B ≥ P + 4` satisfies either
    energy inequality, so the master theorems never prove `nl_bal(2m+1) ≤ parsevalBalNL m - 4`. -/
theorem cascade_gain_at_most_two {m : Nat} (hm : 3 ≤ m) :
    (∀ (k : Nat) (B q : Int), 2 ≤ k → k + 1 ≤ 2 * m + 1 → 0 ≤ q →
      B = (2 : Int) ^ k * (2 * q + 1) → parsevalBalPeak m + 4 ≤ B →
      ¬ (((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
          ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
          (2 : Int) ^ (2 * (2 * m + 1)))) ∧
    (∀ (r : Nat) (B' q : Int), 3 ≤ r → r ≤ 2 * m → 0 ≤ q →
      B' = (2 : Int) ^ r * (2 * q + 1) → parsevalBalPeak m + 4 ≤ B' + 4 →
      ¬ ((2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (2 * m + 1)))) := by
  obtain ⟨_, hPN, _, hS2⟩ := peak_facts hm
  have hP8 : 8 ≤ parsevalBalPeak m := by unfold parsevalBalPeak; omega
  have hNpos : 0 < (2 : Int) ^ (2 * m + 1) := two_pow_pos _
  constructor
  · intro k B q hk2 hkn hq hB hPB hE
    rw [(energyA_key (n := 2 * m + 1) (by omega) (by omega) B).1, two_sq_pow] at hE
    have hsB := s_le_of_decomp hq hB
    have hs4 := four_le_two_pow hk2
    have hX : parsevalBalPeak m * parsevalBalPeak m ≤ (B - 2) * (B - 2) :=
      sq_mono (by omega) (by omega)
    have hBs : (B - (2 : Int) ^ k) * (B - (2 : Int) ^ k) ≤ (B - 2) * (B - 2) :=
      sq_mono (by omega) (by omega)
    generalize (2 : Int) ^ (2 * m + 1) = N at *
    generalize (B - 2) * (B - 2) = X at *
    have h1 := Int.mul_le_mul_of_nonneg_left (show X + 4 ≤ X - 4 + 2 * (2 : Int) ^ k by omega)
      (Int.le_of_lt hNpos)
    have h2 := Int.mul_le_mul_of_nonneg_left (show N + 1 ≤ X by omega) (show 0 ≤ N - 1 by omega)
    rw [mul_pred_succ, Int.sub_mul, Int.one_mul] at h2
    rw [Int.mul_add] at h1
    omega
  · intro r B' q hr3 hrm hq hB' hPB hE
    rw [energyB_key (M := 2 * m) (by omega) (by omega) B', two_sq_pow] at hE
    have hsB := s_le_of_decomp hq hB'
    have hs8 : (8 : Int) ≤ (2 : Int) ^ r := by
      have : r = 3 + (r - 3) := by omega
      rw [this, int_pow_add]
      have := two_pow_pos (r - 3)
      change (8 : Int) ≤ 8 * (2 : Int) ^ (r - 3); omega
    have hY : parsevalBalPeak m * parsevalBalPeak m ≤ (B' + 1) * (B' + 1) :=
      sq_mono (by omega) (by omega)
    have hBs1 : (B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r) ≤ B' * B' := sq_mono (by omega) (by omega)
    have hBs2 : B' * B' ≤ (B' + 1) * (B' + 1) := sq_mono (by omega) (by omega)
    generalize (2 : Int) ^ (2 * m + 1) = N at *
    generalize (B' + 1) * (B' + 1) = Y at *
    have h1 := Int.mul_le_mul_of_nonneg_left (show Y + 15 ≤ Y + 7 + (2 : Int) ^ r by omega)
      (Int.le_of_lt hNpos)
    have h2 := Int.mul_le_mul_of_nonneg_left (show N + 1 ≤ Y by omega) (show 0 ≤ N - 1 by omega)
    rw [mul_pred_succ, Int.sub_mul, Int.one_mul] at h2
    rw [Int.mul_add] at h1
    omega

theorem two_adic_decomp (x : Nat) (hx : 0 < x) : ∃ j q : Nat, x = 2 ^ j * (2 * q + 1) := by
  by_cases h : x % 2 = 1
  · exact ⟨0, x / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩
  · obtain ⟨j, q, hq⟩ := two_adic_decomp (x / 2) (by omega)
    refine ⟨j + 1, q, ?_⟩
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 (2 * q + 1), ← Nat.mul_assoc, ← hq]
    omega
termination_by x
decreasing_by omega

theorem peak_gap_eq {m : Nat} :
    (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m = parsevalBalPeak m := by
  unfold parsevalBalNL parsevalBalPeak
  rw [Int.pow_succ]; omega

/-- **Exact coverage (v3).** Some instance of Master Theorem I-B or II applies at the balanced
    Parseval ceiling in dimension `2m + 1` iff `b_(m+1) = 1` or `(b_m, b_(m+1), b_(m+2)) = (0,0,1)`,
    where `b_j = sqrtStep j % 2` is the `j`-th bit of `√2`. -/
theorem exact_coverage {m : Nat} (hm : 3 ≤ m) :
    ((∃ (k : Nat) (B q : Int), 2 ≤ k ∧ k + 1 ≤ 2 * m + 1 ∧ 0 ≤ q ∧
        B = (2 : Int) ^ k * (2 * q + 1) ∧
        (((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) * (B * B) +
          ((2 : Int) ^ (2 * m + 1 - (k - 1)) - 1) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
          (2 : Int) ^ (2 * (2 * m + 1))) ∧
        (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ B) ∨
     (∃ (r : Nat) (B' q : Int), 3 ≤ r ∧ r ≤ 2 * m ∧ 0 ≤ q ∧
        B' = (2 : Int) ^ r * (2 * q + 1) ∧
        ((2 : Int) ^ (2 * m) * ((B' + 4) * (B' + 4)) +
          ((2 : Int) ^ (2 * m) - (2 : Int) ^ (2 * m - (r - 1))) * (B' * B') +
          ((2 : Int) ^ (2 * m - (r - 1)) - 1) * ((B' - (2 : Int) ^ r) * (B' - (2 : Int) ^ r)) <
          (2 : Int) ^ (2 * (2 * m + 1))) ∧
        (2 : Int) ^ (2 * m + 1) - 2 * parsevalBalNL m ≤ B' + 4)) ↔
    (sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) := by
  obtain ⟨_, _, hPle, hS2⟩ := peak_facts hm
  have hgain := cascade_gain_at_most_two hm
  rw [peak_gap_eq]
  constructor
  · rintro (⟨k, B, q, hk2, hkn, hq, hB, hE, hd⟩ | ⟨r, B', q, hr3, hrm, hq, hB', hE, hd⟩)
    · -- 4 ∣ B, so B = P or B ≥ P + 4
      have h4 : B = 4 * ((2 : Int) ^ (k - 2) * (2 * q + 1)) := by
        have hs : (2 : Int) ^ k = 4 * (2 : Int) ^ (k - 2) := by
          have : k = 2 + (k - 2) := by omega
          conv => lhs; rw [this]
          rw [int_pow_add]; rfl
        rw [hB, hs, Int.mul_assoc]
      have hcase : B = parsevalBalPeak m ∨ parsevalBalPeak m + 4 ≤ B := by
        unfold parsevalBalPeak at hd ⊢; omega
      rcases hcase with hBP | hge
      · left; exact ((tierA_exact_criterion hm hk2 hkn B q hq hBP hB).2.mp
          ((tierA_exact_criterion hm hk2 hkn B q hq hBP hB).1.mp hE))
      · exact absurd hE (hgain.1 k B q hk2 hkn hq hB hge)
    · have h8 : B' = 8 * ((2 : Int) ^ (r - 3) * (2 * q + 1)) := by
        have hs : (2 : Int) ^ r = 8 * (2 : Int) ^ (r - 3) := by
          have : r = 3 + (r - 3) := by omega
          conv => lhs; rw [this]
          rw [int_pow_add]; rfl
        rw [hB', hs, Int.mul_assoc]
      have hcase : B' + 4 = parsevalBalPeak m ∨ parsevalBalPeak m + 4 ≤ B' + 4 := by
        unfold parsevalBalPeak at hd ⊢; omega
      rcases hcase with hBP | hge
      · have hdig := (tierB_exact_criterion hm hr3 hrm B' q hq hBP hB').2.mp
          ((tierB_exact_criterion hm hr3 hrm B' q hq hBP hB').1.mp hE)
        have hev : sqrtStep m % 2 = 0 := by
          unfold parsevalBalPeak at hBP
          have : (sqrtStep m : Int) % 2 = 0 := by omega
          omega
        omega
      · exact absurd hE (hgain.2 r B' q hr3 hrm hq hB' hge)
  · intro hdig
    by_cases hA : sqrtStep (m + 1) % 2 = 1
    · left
      obtain ⟨j, q, hjq⟩ := two_adic_decomp (sqrtStep m + 1) (by omega)
      have hjqI : (sqrtStep m : Int) + 1 = (2 : Int) ^ j * (2 * (q : Int) + 1) := by exact_mod_cast hjq
      have hB : parsevalBalPeak m = (2 : Int) ^ (j + 2) * (2 * (q : Int) + 1) := by
        unfold parsevalBalPeak
        rw [hjqI, int_pow_add]
        show (4 : Int) * ((2 : Int) ^ j * (2 * (q : Int) + 1)) = (2 : Int) ^ j * 4 * (2 * (q : Int) + 1)
        rw [Int.mul_comm ((2 : Int) ^ j) 4, Int.mul_assoc]
      have hkm : j + 2 ≤ m + 1 :=
        pow_le_imp_le (Int.le_trans (s_le_of_decomp (Int.ofNat_zero_le q) hB) hPle)
      have hcrit := tierA_exact_criterion hm (k := j + 2) (by omega) (by omega)
        (parsevalBalPeak m) q (Int.ofNat_zero_le q) rfl hB
      exact ⟨j + 2, parsevalBalPeak m, q, by omega, by omega, Int.ofNat_zero_le q, hB,
        hcrit.1.mpr (hcrit.2.mpr hA), Int.le_refl _⟩
    · right
      have hev : sqrtStep m % 2 = 0 := by omega
      have hB2 : sqrtStep (m + 2) % 2 = 1 := by omega
      obtain ⟨j, q, hjq⟩ := two_adic_decomp (sqrtStep m) (by omega)
      have hj1 : 1 ≤ j := by
        apply Nat.le_of_not_lt; intro hj0
        have : j = 0 := by omega
        subst this; rw [Nat.pow_zero, Nat.one_mul] at hjq; omega
      have hjqI : (sqrtStep m : Int) = (2 : Int) ^ j * (2 * (q : Int) + 1) := by exact_mod_cast hjq
      have hB' : parsevalBalPeak m - 4 = (2 : Int) ^ (j + 2) * (2 * (q : Int) + 1) := by
        have : parsevalBalPeak m - 4 = 4 * (sqrtStep m : Int) := by unfold parsevalBalPeak; omega
        rw [this, hjqI, int_pow_add]
        show (4 : Int) * ((2 : Int) ^ j * (2 * (q : Int) + 1)) = (2 : Int) ^ j * 4 * (2 * (q : Int) + 1)
        rw [Int.mul_comm ((2 : Int) ^ j) 4, Int.mul_assoc]
      have hrm : j + 2 ≤ m + 1 :=
        pow_le_imp_le (Int.le_trans (s_le_of_decomp (Int.ofNat_zero_le q) hB')
          (by have := hPle; omega))
      have hcrit := tierB_exact_criterion hm (r := j + 2) (by omega) (by omega)
        (parsevalBalPeak m - 4) q (Int.ofNat_zero_le q) (by omega) hB'
      exact ⟨j + 2, parsevalBalPeak m - 4, q, by omega, by omega, Int.ofNat_zero_le q, hB',
        hcrit.1.mpr (hcrit.2.mpr (Or.inr hB2)), by omega⟩

/-- Linear twist: a zero of `W_F` at `a0` makes `F ⊕ (a0 · x)` balanced, with the same
    nonlinearity. -/
theorem twist_balanced_nl {n : Nat} (F : Vec n → Bool) (a0 : Vec n) (d : Int)
    (hnl : hasNonlinearityAtLeast n F d) (hz : walshBool F a0 = 0) :
    isBalanced n (fun x => xor (F x) (dot a0 x)) ∧
    hasNonlinearityAtLeast n (fun x => xor (F x) (dot a0 x)) d := by
  constructor
  · unfold walshBool walsh at hz
    have h1 : ∀ x : Vec n, sign (F x) * sign (dot a0 x) =
        1 - 2 * (if xor (F x) (dot a0 x) then 1 else 0) := by
      intro x; cases F x <;> cases dot a0 x <;> rfl
    rw [sumVecs_congr h1, sumVecs_sub, sumVecs_const, sumVecs_mul_left, Int.mul_one] at hz
    unfold isBalanced hammingWeight
    dsimp only
    omega
  · intro a c
    have h0 := hnl (xorVec a a0) c
    unfold hammingDist at h0 ⊢
    have h : ∀ x : Vec n,
        (if (xor (F x) (dot a0 x) != affine a c x) = true then (1 : Int) else 0) =
        (if (F x != affine (xorVec a a0) c x) = true then (1 : Int) else 0) := by
      intro x
      unfold affine; rw [dot_xor_left]
      cases F x <;> cases dot a x <;> cases dot a0 x <;> cases c <;> rfl
    rw [sumVecs_congr h]; exact h0

/-- **Beating the balanced Parseval ceiling, exactly characterised (v3).** -/
theorem digit_criterion_beats_balanced_parseval {m : Nat} (hm : 3 ≤ m)
    (hdig : sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) :
    ¬ ∃ F : Vec (2 * m + 1) → Bool,
      isBalanced (2 * m + 1) F ∧ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) := by
  rcases (exact_coverage hm).mpr hdig with
    ⟨k, B, q, hk2, hkn, hq, hB, hE, hd⟩ | ⟨r, B', q, hr3, hrm, hq, hB', hE, hd⟩
  · exact balanced_tierA_no_nl hk2 hkn B q hq hB hE _ hd
  · exact balanced_tierB_no_nl (m := 2 * m) hr3 hrm B' q hq hB' hE _ hd

/-- **Zero-free spectra in every covered dimension (v3).** -/
theorem covered_dimension_zero_free {m : Nat} (hm : 3 ≤ m)
    (hdig : sqrtStep (m + 1) % 2 = 1 ∨
      (sqrtStep m % 2 = 0 ∧ sqrtStep (m + 1) % 2 = 0 ∧ sqrtStep (m + 2) % 2 = 1)) :
    ∀ F : Vec (2 * m + 1) → Bool, hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
      ∀ a : Vec (2 * m + 1), walshBool F a ≠ 0 := by
  intro F hnl a hz
  obtain ⟨hbal, hnl'⟩ := twist_balanced_nl F a _ hnl hz
  exact digit_criterion_beats_balanced_parseval hm hdig ⟨_, hbal, hnl'⟩

/-- **2-adic rigidity in every Tier-A dimension (v3).** If `b_(m+1) = 1` and
    `parsevalBalPeak m = 2^k (2q + 1)`, every function reaching the ceiling has
    `W_F(a) ≡ 2^k (mod 2^(k+1))` for all `a`. -/
theorem tierA_dimension_residue {m k : Nat} (hm : 3 ≤ m) (hA : sqrtStep (m + 1) % 2 = 1)
    (hk2 : 2 ≤ k) (q : Int) (hq : 0 ≤ q) (hB : parsevalBalPeak m = (2 : Int) ^ k * (2 * q + 1)) :
    ∀ F : Vec (2 * m + 1) → Bool, hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m) →
      ∀ a : Vec (2 * m + 1), walshBool F a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  intro F hnl
  obtain ⟨_, _, hPle, _⟩ := peak_facts hm
  have hkm : k ≤ m + 1 := pow_le_imp_le (Int.le_trans (s_le_of_decomp hq hB) hPle)
  have hodd := (digitA hm).mpr hA
  have hgap := tierA_gap (n := 2 * m + 1) hk2 (by omega) (parsevalBalPeak m) q hB hodd
  have hs4 := four_le_two_pow hk2
  have hNpos : 0 < (2 : Int) ^ (2 * m + 1) := two_pow_pos _
  have hEk : ((2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1 - (k - 1))) *
        (parsevalBalPeak m * parsevalBalPeak m) +
      (2 : Int) ^ (2 * m + 1 - (k - 1)) *
        ((parsevalBalPeak m - (2 : Int) ^ k) * (parsevalBalPeak m - (2 : Int) ^ k)) <
      (2 : Int) ^ (2 * (2 * m + 1)) := by
    rw [(energyA_key (n := 2 * m + 1) (by omega) (by omega) _).2, two_sq_pow]
    have := Int.mul_lt_mul_of_pos_left
      (show (parsevalBalPeak m - 2) * (parsevalBalPeak m - 2) - 4 + 2 * (2 : Int) ^ k <
        (2 : Int) ^ (2 * m + 1) by omega) hNpos
    exact this
  exact unconstrained_exact_residue (n := 2 * m + 1) hk2 (by omega) F (parsevalBalPeak m) q hq hB
    (by omega) (abs_walshBool_le_of_nl F (parsevalBalNL m) (parsevalBalPeak m) hnl
      (by rw [peak_gap_eq]; exact Int.le_refl _)) hEk

/-! ## Section 8: Walsh-Phase Pairing and the Covering Radius of `RM(1, n)` -/

/-- `(-1)^z` for an integer `z`. -/
def par (z : Int) : Int := if z % 2 = 0 then 1 else -1

theorem par_add (x y : Int) : par (x + y) = par x * par y := by
  unfold par
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0 <;>
    simp only [hx, hy, ↓reduceIte] <;>
    (by_cases hxy : (x + y) % 2 = 0 <;> simp only [hxy, ↓reduceIte] <;> omega)

theorem par_congr {x y : Int} (h : x % 2 = y % 2) : par x = par y := by
  unfold par; rw [h]

theorem sumVecs_swap : {n : Nat} → {m : Nat} → (f : Vec n → Vec m → Int) →
    sumVecs (fun a => sumVecs (fun b => f a b)) = sumVecs (fun b => sumVecs (fun a => f a b))
  | 0, _, _ => rfl
  | _ + 1, _, f => by
    show sumVecs (fun v => sumVecs (fun b => f (consVec false v) b)) +
        sumVecs (fun v => sumVecs (fun b => f (consVec true v) b)) =
      sumVecs (fun b => sumVecs (fun v => f (consVec false v) b) +
        sumVecs (fun v => f (consVec true v) b))
    rw [sumVecs_swap, sumVecs_swap (fun v b => f (consVec true v) b), sumVecs_add]

theorem sumVecs_neg {n : Nat} (f : Vec n → Int) :
    sumVecs (fun x => -f x) = -sumVecs f := by
  have := sumVecs_mul_left (-1) f
  simp only [Int.neg_mul, Int.one_mul] at this; exact this

theorem sumVecs_mul_right {n : Nat} (f : Vec n → Int) (c : Int) :
    sumVecs (fun x => f x * c) = sumVecs f * c := by
  rw [Int.mul_comm (sumVecs f) c, ← sumVecs_mul_left]
  apply sumVecs_congr; intro x; exact Int.mul_comm _ _

theorem xor_comm3 {n : Nat} (a b h : Vec n) :
    xorVec (xorVec h b) a = xorVec (xorVec a b) h := by
  funext i; simp only [xorVec]; cases a i <;> cases b i <;> cases h i <;> rfl

/-- A Boolean-valued phase (an integer function read mod 2) whose third differences vanish
    is quadratic; in an odd dimension it has a nonzero linear structure `h`:
    `w(a) + w(a + h)` is constant mod 2. The proof is a character-sum count:
    otherwise `(∑_a (-1)^w(a))^2 = 2^n`, impossible when `2^n` is not a square. -/
theorem exists_linear_structure {n : Nat} (hns : ∀ z : Nat, z * z ≠ 2 ^ n)
    (w : Vec n → Int) (hcube : ∀ a b c : Vec n, diffs [a, b, c] w zeroVec % 2 = 0) :
    ∃ h : Vec n, h ≠ zeroVec ∧
      ∀ a, (w a + w (xorVec a h) - w zeroVec - w h) % 2 = 0 := by
  apply Classical.byContradiction
  intro hno
  have hno' : ∀ h : Vec n, h ≠ zeroVec →
      ∃ b, (w b + w (xorVec b h) - w zeroVec - w h) % 2 = 1 := by
    intro h hh
    apply Classical.byContradiction; intro hb
    exact hno ⟨h, hh, fun a => by
      have : ¬ (w a + w (xorVec a h) - w zeroVec - w h) % 2 = 1 := fun h1 => hb ⟨a, h1⟩
      omega⟩
  let T : Vec n → Int := fun h => sumVecs (fun a => par (w a + w (xorVec a h)))
  have hT : ∀ h, T h = if isZeroVec h then (2 : Int) ^ n else 0 := by
    intro h
    cases hz : isZeroVec h
    · have hh : h ≠ zeroVec := by
        intro e; rw [e, isZeroVec_zero] at hz; exact Bool.noConfusion hz
      obtain ⟨b, hb⟩ := hno' h hh
      let ℓ : Vec n → Int := fun a => w a + w (xorVec a h) - w zeroVec - w h
      have hadd : ∀ a, par (ℓ (xorVec a b)) = -par (ℓ a) := by
        intro a
        have hc := hcube a b h
        simp only [diffs, diff, xorVec_zero_left] at hc
        rw [xor_comm3, xorVec_comm b a, xorVec_comm h a, xorVec_comm h b] at hc
        have e : (ℓ (xorVec a b)) % 2 = (ℓ a + ℓ b) % 2 := by
          dsimp only [ℓ]
          omega
        rw [par_congr e, par_add]
        have : par (ℓ b) = -1 := by unfold par; dsimp only [ℓ]; rw [if_neg (by omega)]
        rw [this]; omega
      have hsum : sumVecs (fun a => par (ℓ a)) = 0 := by
        have hs := sumVecs_xor_shift b (fun a => par (ℓ a))
        rw [sumVecs_congr hadd, sumVecs_neg] at hs
        omega
      have hsplit : ∀ a, par (w a + w (xorVec a h)) = par (ℓ a) * par (w zeroVec + w h) := by
        intro a
        rw [← par_add]; congr 1; dsimp only [ℓ]; omega
      show sumVecs (fun a => par (w a + w (xorVec a h))) = 0
      rw [sumVecs_congr hsplit, sumVecs_mul_right, hsum, Int.zero_mul]
    · have hh : h = zeroVec := (isZeroVec_true_iff h).mp hz
      subst hh
      have h1 : ∀ a, par (w a + w (xorVec a zeroVec)) = 1 := by
        intro a; rw [xorVec_zero_right]; unfold par; rw [if_pos (by omega)]
      show sumVecs (fun a => par (w a + w (xorVec a zeroVec))) = 2 ^ n
      rw [sumVecs_congr h1, sumVecs_const, Int.mul_one]
  let σ : Vec n → Int := fun a => par (w a)
  have hsq : sumVecs σ * sumVecs σ = sumVecs T := by
    have h1 : sumVecs σ * sumVecs σ = sumVecs (fun a => sumVecs (fun h => σ a * σ (xorVec h a))) := by
      rw [← sumVecs_mul_right]
      apply sumVecs_congr; intro a
      rw [← sumVecs_xor_shift a σ, ← sumVecs_mul_left]
    rw [h1, sumVecs_swap]
    apply sumVecs_congr; intro h
    apply sumVecs_congr; intro a
    dsimp only [σ]; rw [← par_add, xorVec_comm h a]
  rw [sumVecs_congr hT, sumVecs_delta_zero] at hsq
  have hnat : (sumVecs σ).natAbs * (sumVecs σ).natAbs = 2 ^ n := by
    have := Int.natAbs_mul_self' (sumVecs σ)
    rw [hsq] at this
    exact_mod_cast this
  exact hns _ hnat

/-- Polynomial identities over `Int`: expand, sort monomials, close with `omega`. -/
local macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
      Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] <;> (try simp only [← Int.mul_assoc]) <;> omega))

def iabs (z : Int) : Int := if 0 ≤ z then z else -z

theorem iabs_nonneg (z : Int) : 0 ≤ iabs z := by
  unfold iabs
  by_cases h : 0 ≤ z
  · rw [if_pos h]; exact h
  · rw [if_neg h]; omega

theorem iabs_sq (z : Int) : iabs z * iabs z = z * z := by
  unfold iabs; split
  · rfl
  · rw [Int.neg_mul_neg]

theorem one_le_sq_of_odd {g : Int} (h : g % 2 = 1) : 1 ≤ g * g := by
  by_cases h0 : 0 ≤ g
  · have h1 : 1 ≤ g := by omega
    have := Int.mul_le_mul h1 h1 (by decide) (by omega); omega
  · have h2 : 1 ≤ -g := by omega
    have := Int.mul_le_mul h2 h2 (by decide) (by omega)
    rw [Int.neg_mul_neg] at this; omega

/-- An integer `≡ 2s (mod 4s)` has absolute value at least `2s`. -/
theorem abs_ge_of_odd_multiple {s S q : Int} (hs : 0 < s) (hS : S = 2 * s * (2 * q + 1)) :
    2 * s ≤ iabs S := by
  unfold iabs
  cases Int.le_total 0 q with
  | inl hq =>
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (show 0 ≤ 2 * s by omega)
    rw [Int.mul_one] at this
    rw [if_pos (by omega)]; omega
  | inr hq =>
    by_cases h0 : q = 0
    · subst h0; rw [hS]; simp only [Int.mul_zero, Int.zero_add, Int.mul_one]
      rw [if_pos (by omega)]; omega
    · have := Int.mul_le_mul_of_nonneg_left (show 2 * q + 1 ≤ -1 by omega) (show 0 ≤ 2 * s by omega)
      rw [Int.mul_neg, Int.mul_one] at this
      rw [if_neg (by omega)]; omega

/-- Pointwise core of the pairing argument, for `W(a)`, `W(a + h)` and the sign `ε`. -/
theorem pair_point {s B w1 w2 ε : Int} (hs : 0 < s) (hε : ε = 1 ∨ ε = -1)
    (h1 : -B ≤ w1 ∧ w1 ≤ B) (h2 : -B ≤ w2 ∧ w2 ≤ B)
    (hr : w1 % (2 * s) = s) (hd : (w1 - ε * w2) % (4 * s) = 0) :
    s ≤ B ∧
    w1 * w1 + w2 * w2 + 2 * s * iabs (w1 - ε * w2) ≤ 2 * (B * B) ∧
    (w1 - ε * w2) * (w1 - ε * w2) ≤ 2 * (B - s) * iabs (w1 - ε * w2) := by
  have er := Int.emod_add_ediv w1 (2 * s)
  have ed := Int.emod_add_ediv (w1 - ε * w2) (4 * s)
  rw [hr] at er; rw [hd] at ed
  generalize w1 / (2 * s) = q1 at er
  generalize (w1 - ε * w2) / (4 * s) = q2 at ed
  have hsum : 2 * (w1 * w1 + w2 * w2) =
      (w1 + ε * w2) * (w1 + ε * w2) + (w1 - ε * w2) * (w1 - ε * w2) := by
    rcases hε with rfl | rfl <;> int_ring
  have hS : w1 + ε * w2 = 2 * s * (2 * (q1 - q2) + 1) := by
    have e1 : w1 + ε * w2 = 2 * w1 - (w1 - ε * w2) := by omega
    rw [e1, ← ed, ← er]; int_ring
  have hσ := abs_ge_of_odd_multiple hs hS
  have hlin : iabs (w1 + ε * w2) + iabs (w1 - ε * w2) ≤ 2 * B := by
    unfold iabs; rcases hε with rfl | rfl <;> (split <;> split <;> omega)
  generalize hD : w1 - ε * w2 = D at *
  generalize hS' : w1 + ε * w2 = S at *
  have hδ := iabs_nonneg D
  generalize hdl : iabs D = δ at *
  have hσsq := iabs_sq S
  have hδsq := iabs_sq D
  rw [hdl] at hδsq
  generalize iabs S = σ at *
  have hsq := sq_mono (show 0 ≤ σ by omega) (show σ ≤ 2 * B - δ by omega)
  have hexp : (2 * B - δ) * (2 * B - δ) = 4 * (B * B) - 4 * (B * δ) + δ * δ := by int_ring
  have hnn := Int.mul_nonneg hδ (show 0 ≤ 2 * (B - s) - δ by omega)
  have hexp2 : δ * (2 * (B - s) - δ) = 2 * (B * δ) - 2 * (s * δ) - δ * δ := by int_ring
  have e3 : 2 * s * δ = 2 * (s * δ) := by rw [Int.mul_assoc]
  have e4 : 2 * (B - s) * δ = 2 * (B * δ) - 2 * (s * δ) := by int_ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [e3]; omega
  · rw [e4]; omega

theorem sum_sign_dot_ne_zero {n : Nat} (h : Vec n) (hh : h ≠ zeroVec) :
    sumVecs (fun x => sign (dot h x)) = 0 := by
  have hex : ∃ p : Fin n, h p = true := by
    apply Classical.byContradiction; intro hn; apply hh; funext i
    cases hi : h i with
    | false => rfl
    | true => exact False.elim (hn ⟨i, hi⟩)
  obtain ⟨p, hp⟩ := hex
  have hbp : dot h (basisVec p) = true := by rw [dot_basisVec, hp]
  have hshift := sumVecs_xor_shift (basisVec p) (fun x => sign (dot h x))
  have hflip : ∀ x : Vec n, sign (dot h (xorVec x (basisVec p))) = -sign (dot h x) := by
    intro x; rw [dot_xor_right, hbp, sign_xor]; cases dot h x <;> rfl
  rw [sumVecs_congr hflip, sumVecs_neg] at hshift
  omega

theorem walsh_shift {n : Nat} (g : Vec n → Int) (a h : Vec n) :
    walsh g (xorVec a h) = walsh (fun x => g x * sign (dot h x)) a := by
  unfold walsh; apply sumVecs_congr; intro x
  rw [dot_xor_left, sign_xor]; int_ring

/-- **Walsh-phase pairing theorem.** Let `g` be any odd-integer-valued function on `F_2^n`
    whose Walsh spectrum satisfies `W(a) ≡ s (mod 2s)` and `|W(a)| ≤ B`. If the phase of `W`
    has a nonzero linear structure `h`, in the form `W(a) ≡ ε W(a + h) (mod 4s)` with a fixed
    sign `ε`, then `2^n + s B ≤ B^2`. -/
theorem phase_pairing {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1)
    (s B : Int) (hs : 0 < s)
    (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B)
    (hres : ∀ a, walsh g a % (2 * s) = s)
    (h : Vec n) (hh : h ≠ zeroVec) (ε : Int) (hε : ε = 1 ∨ ε = -1)
    (hstruct : ∀ a, (walsh g a - ε * walsh g (xorVec a h)) % (4 * s) = 0) :
    (2 : Int) ^ n + s * B ≤ B * B := by
  have hp : ∀ a, s ≤ B ∧
      walsh g a * walsh g a + walsh g (xorVec a h) * walsh g (xorVec a h) +
        2 * s * iabs (walsh g a - ε * walsh g (xorVec a h)) ≤ 2 * (B * B) ∧
      (walsh g a - ε * walsh g (xorVec a h)) * (walsh g a - ε * walsh g (xorVec a h)) ≤
        2 * (B - s) * iabs (walsh g a - ε * walsh g (xorVec a h)) :=
    fun a => pair_point hs hε (hcap a) (hcap (xorVec a h)) (hres a) (hstruct a)
  have hsB := (hp zeroVec).1
  -- energy of the pairs
  have hA := sumVecs_mono (fun a => (hp a).2.1)
  rw [sumVecs_add, sumVecs_add, sumVecs_mul_left, sumVecs_const,
    sumVecs_xor_shift h (fun a => walsh g a * walsh g a)] at hA
  have hB := sumVecs_mono (fun a => (hp a).2.2)
  rw [sumVecs_mul_left] at hB
  -- Parseval for `g`
  have hY := walsh_parseval g
  have hG : (2 : Int) ^ n ≤ sumVecs (fun x => g x * g x) := by
    have := sumVecs_mono (fun x => one_le_sq_of_odd (hodd x))
    rw [sumVecs_const, Int.mul_one] at this; exact this
  -- Parseval for the half-space part `C = (W - ε W(· + h)) / 2`
  have hDw : ∀ a, walsh g a - ε * walsh g (xorVec a h) =
      walsh (fun x => g x * (1 - ε * sign (dot h x))) a := by
    intro a; rw [walsh_shift]; unfold walsh
    rw [← sumVecs_mul_left, ← sumVecs_sub]; apply sumVecs_congr; intro x; int_ring
  have hZ : sumVecs (fun a => (walsh g a - ε * walsh g (xorVec a h)) *
      (walsh g a - ε * walsh g (xorVec a h))) =
      (2 : Int) ^ n * sumVecs (fun x => (g x * (1 - ε * sign (dot h x))) *
        (g x * (1 - ε * sign (dot h x)))) := by
    rw [sumVecs_congr (fun a => by rw [hDw a]), walsh_parseval]
  have hG2 : (2 : Int) ^ n * 2 ≤ sumVecs (fun x => (g x * (1 - ε * sign (dot h x))) *
      (g x * (1 - ε * sign (dot h x)))) := by
    have hpt : ∀ x, 2 - 2 * ε * sign (dot h x) ≤
        (g x * (1 - ε * sign (dot h x))) * (g x * (1 - ε * sign (dot h x))) := by
      intro x
      have hg := one_le_sq_of_odd (hodd x)
      have e : (g x * (1 - ε * sign (dot h x))) * (g x * (1 - ε * sign (dot h x))) =
          (g x * g x) * ((1 - ε * sign (dot h x)) * (1 - ε * sign (dot h x))) := by int_ring
      rw [e]
      have hc : (1 - ε * sign (dot h x)) * (1 - ε * sign (dot h x)) = 2 - 2 * ε * sign (dot h x) ∧
          0 ≤ 2 - 2 * ε * sign (dot h x) := by
        rcases hε with rfl | rfl <;> cases dot h x <;> simp [sign] <;> decide
      rw [hc.1]
      have := Int.mul_le_mul_of_nonneg_right hg hc.2
      rw [Int.one_mul] at this; exact this
    have := sumVecs_mono hpt
    rw [sumVecs_sub, sumVecs_const, sumVecs_mul_left, sum_sign_dot_ne_zero h hh] at this
    omega
  -- combine
  have hNpos : 0 < (2 : Int) ^ n := two_pow_pos n
  generalize hX : sumVecs (fun a => iabs (walsh g a - ε * walsh g (xorVec a h))) = X at hA hB
  rw [hZ] at hB
  generalize sumVecs (fun x => (g x * (1 - ε * sign (dot h x))) *
    (g x * (1 - ε * sign (dot h x)))) = G2 at hB hG2
  generalize sumVecs (fun a => walsh g a * walsh g a) = Y at hA hY
  generalize sumVecs (fun x => g x * g x) = G at hY hG
  generalize (2 : Int) ^ n = N at *
  have hYge : N * N ≤ Y := by rw [hY]; exact Int.mul_le_mul_of_nonneg_left hG (by omega)
  have hZge : N * (N * 2) ≤ N * G2 := Int.mul_le_mul_of_nonneg_left hG2 (by omega)
  have e1 : 2 * (B - s) * X = 2 * ((B - s) * X) := by rw [Int.mul_assoc]
  have e2 : 2 * s * X = 2 * (s * X) := by rw [Int.mul_assoc]
  have e3 : N * (2 * (B * B)) = 2 * (N * (B * B)) := by rw [Int.mul_left_comm]
  have e4 : N * (N * 2) = 2 * (N * N) := by int_ring
  rw [e1] at hB; rw [e2, e3] at hA; rw [e4] at hZge
  have hP1 : N * N ≤ (B - s) * X := by omega
  have hsX : s * X ≤ N * (B * B) - N * N := by omega
  have m1 := Int.mul_le_mul_of_nonneg_left hP1 (show 0 ≤ s by omega)
  have m2 := Int.mul_le_mul_of_nonneg_left hsX (show 0 ≤ B - s by omega)
  have e5 : s * ((B - s) * X) = (B - s) * (s * X) := by int_ring
  have e6 : (B - s) * (N * (B * B) - N * N) - s * (N * N) = N * (B * (B * B - N - s * B)) := by
    int_ring
  have hfin : 0 ≤ N * (B * (B * B - N - s * B)) := by omega
  apply Classical.byContradiction; intro hlt
  have hneg : B * B - N - s * B < 0 := by omega
  have h1 : B * (B * B - N - s * B) < 0 := Int.mul_neg_of_pos_of_neg (by omega) hneg
  have h2 : N * (B * (B * B - N - s * B)) < 0 := Int.mul_neg_of_pos_of_neg hNpos h1
  omega

/-- A spectrum `V ≡ 4 (mod 8)` whose third differences are divisible by `16` has a quadratic
    phase; in an odd dimension the phase has a linear structure, in the form needed by
    `phase_pairing` with `s = 4`. -/
theorem quadratic_structure {n : Nat} (hns : ∀ z : Nat, z * z ≠ 2 ^ n)
    (V : Vec n → Int) (h4 : ∀ a, V a % 8 = 4)
    (h16 : ∀ a b c : Vec n, (16 : Int) ∣ diffs [a, b, c] V zeroVec) :
    ∃ h : Vec n, h ≠ zeroVec ∧ ∃ ε : Int, (ε = 1 ∨ ε = -1) ∧
      ∀ a, (V a - ε * V (xorVec a h)) % 16 = 0 := by
  have hrep : ∃ w : Vec n → Int, ∀ x, V x = 8 * w x + 4 :=
    ⟨fun x => V x / 8, fun x => by
      show V x = 8 * (V x / 8) + 4
      have := Int.emod_add_ediv (V x) 8; rw [h4 x] at this; omega⟩
  obtain ⟨w, hw⟩ := hrep
  have hcube : ∀ a b c : Vec n, diffs [a, b, c] w zeroVec % 2 = 0 := by
    intro a b c
    obtain ⟨k, hk⟩ := h16 a b c
    simp only [diffs, diff, xorVec_zero_left, hw] at hk ⊢
    omega
  obtain ⟨h, hh, hlin⟩ := exists_linear_structure hns w hcube
  refine ⟨h, hh, ?_⟩
  by_cases hp : (w zeroVec + w h) % 2 = 0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    have := hlin a; rw [hw, hw]; omega
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    have := hlin a; rw [hw, hw]; omega

theorem sign_mod2 (b : Bool) : sign b % 2 = 1 := by cases b <;> decide

theorem walshBool_shift_input {n : Nat} (F : Vec n → Bool) (c a : Vec n) :
    walshBool (fun x => F (xorVec x c)) a = sign (dot c a) * walshBool F a := by
  unfold walshBool walsh
  dsimp only
  rw [← sumVecs_mul_left]
  have e1 : ∀ y, sign (dot c a) * (sign (F y) * sign (dot a y)) =
      sign (F y) * sign (dot a (xorVec y c)) := by
    intro y; rw [dot_xor_right, sign_xor, dot_comm a c]; int_ring
  rw [sumVecs_congr e1, ← sumVecs_xor_shift c (fun y => sign (F y) * sign (dot a (xorVec y c)))]
  apply sumVecs_congr; intro x
  show sign (F (xorVec x c)) * sign (dot a x) =
    sign (F (xorVec x c)) * sign (dot a (xorVec (xorVec x c) c))
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right]

/-- Centering an odd-weight spectrum: `κ (-1)^(c·a) W_F(a) - 2` is the Walsh transform of an
    odd-integer-valued function (one input value changed by `2`). -/
theorem walsh_centered {n : Nat} (F : Vec n → Bool) (c : Vec n) (κ : Int) (a : Vec n) :
    walsh (fun x => κ * sign (F (xorVec x c)) - 2 * (if isZeroVec x then 1 else 0)) a =
      κ * walshBool (fun x => F (xorVec x c)) a - 2 := by
  unfold walsh
  have hδ : ∀ x : Vec n, (2 * (if isZeroVec x then (1 : Int) else 0)) * sign (dot a x) =
      if isZeroVec x then 2 else 0 := by
    intro x
    cases hz : isZeroVec x
    · simp
    · rw [(isZeroVec_true_iff x).mp hz, dot_zero_right]; rfl
  have e : ∀ x : Vec n, (κ * sign (F (xorVec x c)) - 2 * (if isZeroVec x then 1 else 0)) *
      sign (dot a x) = κ * (sign (F (xorVec x c)) * sign (dot a x)) -
      (if isZeroVec x then 2 else 0) := by
    intro x; rw [← hδ x]; int_ring
  rw [sumVecs_congr e, sumVecs_sub, sumVecs_mul_left, sumVecs_delta_zero]
  rfl

/-- Odd-weight spectra (`W ≡ 2 mod 4`) have an affine phase mod 8: a sign `κ (-1)^(c·a)` moves
    every coefficient into one prescribed class `t ∈ {2, 6}` mod 8. -/
theorem affine_phase {n : Nat} (hn : 3 ≤ n) (F : Vec n → Bool)
    (h2 : ∀ a, walshBool F a % 4 = 2) (t : Int) (ht : t = 2 ∨ t = 6) :
    ∃ (c : Vec n) (κ : Int), (κ = 1 ∨ κ = -1) ∧
      ∀ a, (κ * (sign (dot c a) * walshBool F a)) % 8 = t := by
  have hrep : ∃ u : Vec n → Int, ∀ x, walshBool F x = 4 * u x + 2 :=
    ⟨fun x => walshBool F x / 4, fun x => by
      show walshBool F x = 4 * (walshBool F x / 4) + 2
      have := Int.emod_add_ediv (walshBool F x) 4; rw [h2 x] at this; omega⟩
  obtain ⟨u, hu⟩ := hrep
  have hdeg : ∀ d1 d2 a : Vec n, diffs [d1, d2] (fun x => u x - u zeroVec) a % 2 = 0 := by
    intro d1 d2 a
    obtain ⟨k, hk⟩ := diffs_walshBool_dvd F [d1, d2] (by simp; omega) a
    simp only [diffs, diff, hu, List.length_cons, List.length_nil] at hk ⊢
    rw [show (2 : Int) ^ (0 + 1 + 1 + 1) = 8 from rfl] at hk
    omega
  obtain ⟨c, hc⟩ := linear_mod2_of_diffs2 (fun x => u x - u zeroVec) (by simp) hdeg
  refine ⟨c, if (u zeroVec % 2 = 0) = (t = 2) then 1 else -1, ?_, fun a => ?_⟩
  · split <;> simp
  · have hca := hc a
    rw [hu a]
    rcases ht with rfl | rfl <;> cases hd : dot c a <;> rw [hd] at hca <;>
      by_cases h0 : u zeroVec % 2 = 0 <;> simp [h0, sign] at hca ⊢ <;> omega

/-- **Two-step covering-radius exclusion.** In a dimension `n ≥ 4` where `2^n` is not a square,
    let `B = 4 (2q + 1)` with `(B - 2)^2 < 2^n` (so `B` is the least even integer above `√(2^n)`
    with `v_2(B) = 2`). Then no Boolean function on `n` variables, balanced or not, has
    `|W_F(a)| ≤ B + 2` for all `a`. -/
theorem covering_radius_two_step {n : Nat} (hns : ∀ z : Nat, z * z ≠ 2 ^ n) (hn : 4 ≤ n)
    (B q : Int) (hq : 0 ≤ q) (hB : B = 4 * (2 * q + 1))
    (hgap : (B - 2) * (B - 2) < (2 : Int) ^ n) (F : Vec n → Bool) :
    ¬ ∀ a, -(B + 2) ≤ walshBool F a ∧ walshBool F a ≤ B + 2 := by
  intro hcap
  have hpar : ∀ a, (walshBool F a - walshBool F zeroVec) % 4 = 0 := by
    intro a
    obtain ⟨k, hk⟩ := diffs_walshBool_dvd F [a] (by simp; omega) zeroVec
    rw [show (2 : Int) ^ ([a].length + 1) = 4 from rfl] at hk
    simp only [diffs, diff, xorVec_zero_left] at hk
    omega
  have hNpos : 0 < (2 : Int) ^ n := two_pow_pos n
  have hsq := sq_sub_expand B 2
  have hB' : B = (2 : Int) ^ 2 * (2 * q + 1) := by rw [hB]; rfl
  by_cases hc : walshBool F zeroVec % 4 = 0
  · -- even weight: `W ≡ 0 (mod 4)`, so `|W| ≤ B`, and the cascade gives `W ≡ 4 (mod 8)`
    have hcapB : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B := by
      intro a; have := hpar a; have := hcap a; omega
    have hgap2 := tierA_gap (n := n) (k := 2) (Nat.le_refl _) (by omega) B q hB' hgap
    rw [show (2 : Int) ^ 2 = 4 from rfl] at hgap2
    have hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (2 - 1))) * (B * B) +
        (2 : Int) ^ (n - (2 - 1)) * ((B - (2 : Int) ^ 2) * (B - (2 : Int) ^ 2)) <
        (2 : Int) ^ (2 * n) := by
      rw [(energyA_key (n := n) (k := 2) (by omega) (by omega) B).2, two_sq_pow]
      apply Int.mul_lt_mul_of_pos_left _ hNpos
      rw [show (2 : Int) ^ 2 = 4 from rfl]; omega
    have hres := unconstrained_exact_residue (n := n) (k := 2) (Nat.le_refl _) (by omega)
      F B q hq hB' hgap hcapB hEk
    have hres8 : ∀ a, walshBool F a % 8 = 4 := hres
    have h16 : ∀ a b c : Vec n, (16 : Int) ∣ diffs [a, b, c] (walshBool F) zeroVec := by
      intro a b c
      have := diffs_walshBool_dvd F [a, b, c] (by simp; omega) zeroVec
      rwa [show (2 : Int) ^ ([a, b, c].length + 1) = 16 from rfl] at this
    obtain ⟨h, hh, ε, hε, hst⟩ := quadratic_structure hns (walshBool F) hres8 h16
    have := phase_pairing (fun x => sign (F x)) (fun x => sign_mod2 _) 4 B (by decide)
      hcapB hres8 h hh ε hε hst
    omega
  · -- odd weight: `W ≡ 2 (mod 4)`; center the spectrum and pair the phase
    have hm2 : ∀ a, walshBool F a % 4 = 2 := by
      intro a
      have h0 := diffs_walshBool_dvd F [] (by simp; omega) zeroVec
      rw [show (2 : Int) ^ (([] : List (Vec n)).length + 1) = 2 from rfl] at h0
      obtain ⟨k, hk⟩ := h0
      simp only [diffs] at hk
      have := hpar a; omega
    obtain ⟨c, κ, hκ, ht⟩ := affine_phase (by omega) F hm2 6 (Or.inr rfl)
    let g' : Vec n → Int := fun x => κ * sign (F (xorVec x c)) - 2 * (if isZeroVec x then 1 else 0)
    have hU : ∀ a, walsh g' a = κ * walshBool (fun x => F (xorVec x c)) a - 2 :=
      fun a => walsh_centered F c κ a
    have hU' : ∀ a, walsh g' a = κ * (sign (dot c a) * walshBool F a) - 2 := by
      intro a; rw [hU, walshBool_shift_input]
    have hodd : ∀ x, g' x % 2 = 1 := by
      intro x
      show (κ * sign (F (xorVec x c)) - 2 * (if isZeroVec x then 1 else 0)) % 2 = 1
      rcases hκ with rfl | rfl <;> cases F (xorVec x c) <;> cases isZeroVec x <;> decide
    have hcapU : ∀ a, -B ≤ walsh g' a ∧ walsh g' a ≤ B := by
      intro a
      rw [hU']
      have h6 := ht a
      have hca := hcap a
      revert h6
      rcases hκ with rfl | rfl <;> cases dot c a <;> intro h6 <;>
        simp only [sign, Bool.false_eq_true, ↓reduceIte] at h6 ⊢ <;> omega
    have hres4 : ∀ a, walsh g' a % 8 = 4 := by
      intro a; rw [hU']; have := ht a; omega
    have h16 : ∀ a b d : Vec n, (16 : Int) ∣ diffs [a, b, d] (walsh g') zeroVec := by
      intro a b d
      have hs : ∀ x, walsh g' x =
          (fun y => κ * walshBool (fun x => F (xorVec x c)) y) x - (fun _ => (2 : Int)) x :=
        fun x => hU x
      rw [diffs_congr _ hs, diffs_sub, diffs_const _ (by simp), Int.sub_zero, diffs_mul_left]
      have := diffs_walshBool_dvd (fun x => F (xorVec x c)) [a, b, d] (by simp; omega) zeroVec
      rw [show (2 : Int) ^ ([a, b, d].length + 1) = 16 from rfl] at this
      obtain ⟨k, hk⟩ := this
      exact ⟨κ * k, by rw [hk, Int.mul_left_comm]⟩
    obtain ⟨h, hh, ε, hε, hst⟩ := quadratic_structure hns (walsh g') hres4 h16
    have := phase_pairing g' hodd 4 B (by decide) hcapU hres4 h hh ε hε hst
    omega

/-- **Covering radius, digit form.** If `(b_m, b_(m+1)) = (0, 1)` (binary digits of `√2`, read off
    `sqrtStep`), every Boolean function on `n = 2m + 1` variables has nonlinearity at most
    `parsevalBalNL m - 2 = ⌊2^(n-1) - 2^(n/2-1)⌋ - 2`. -/
theorem covering_radius_digit {m : Nat} (hm : 3 ≤ m) (hb0 : sqrtStep m % 2 = 0)
    (hb1 : sqrtStep (m + 1) % 2 = 1) :
    ∀ F : Vec (2 * m + 1) → Bool, ¬ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m - 1) := by
  intro F hnl
  have hq : (sqrtStep m : Int) = 2 * ((sqrtStep m / 2 : Nat) : Int) := by
    have : sqrtStep m = 2 * (sqrtStep m / 2) := by omega
    conv => lhs; rw [this]
    push_cast; rfl
  have hB : parsevalBalPeak m = 4 * (2 * ((sqrtStep m / 2 : Nat) : Int) + 1) := by
    unfold parsevalBalPeak; rw [hq]
  have hgap := (digitA hm).mpr hb1
  have hcap := abs_walshBool_le_of_nl F (parsevalBalNL m - 1) (parsevalBalPeak m + 2) hnl
    (by unfold parsevalBalNL parsevalBalPeak; rw [Int.pow_succ]; omega)
  exact covering_radius_two_step (fun z => odd_two_pow_ne_sq m z) (by omega) (parsevalBalPeak m)
    _ (Int.ofNat_zero_le _) hB hgap F (fun a => by have := hcap a; omega)

/-- **Infinite family.** For every `M` there is an odd `n = 2m + 1 ≥ M` with
    `ρ(1, n) ≤ parsevalBalNL m - 2 = ⌊2^(n-1) - 2^(n/2-1)⌋ - 2`: no Boolean function on `n`
    variables, balanced or not, has nonlinearity `parsevalBalNL m - 1` or more. -/
theorem infinitely_many_odd_covering_radius (M : Nat) :
    ∃ m : Nat, M ≤ 2 * m + 1 ∧ 3 ≤ m ∧
      ∀ F : Vec (2 * m + 1) → Bool,
        ¬ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m - 1) := by
  obtain ⟨m, hmM, hm3, hev, h1⟩ := exists_transition_01 M
  exact ⟨m, by omega, hm3, covering_radius_digit hm3 hev (by omega)⟩

/-- Difference divisibility for odd-integer-valued functions: for `ds.length + 1 ≤ n`,
    `2^(ds.length + 1)` divides every iterated difference of `W_g`. -/
theorem diffs_walsh_odd_dvd {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1)
    (ds : List (Vec n)) (hlen : ds.length + 1 ≤ n) (a : Vec n) :
    (2 : Int) ^ (ds.length + 1) ∣ diffs ds (walsh g) a := by
  have hsplit : ∀ b : Vec n, walsh g b =
      walsh (fun _ => (1 : Int)) b - (-2) * walsh (fun x => g x / 2) b := by
    intro b
    unfold walsh
    rw [← sumVecs_mul_left, ← sumVecs_sub]
    apply sumVecs_congr; intro x
    have := Int.emod_add_ediv (g x) 2
    rw [hodd x] at this
    have e : g x = 1 + 2 * (g x / 2) := by omega
    conv => lhs; rw [e]
    int_ring
  rw [diffs_congr ds hsplit a, diffs_sub, diffs_mul_left]
  have hdvd1 : (2 : Int) ^ (ds.length + 1) ∣ diffs ds (walsh (fun _ => (1 : Int))) a := by
    apply diffs_dvd_of_pointwise_dvd ds
    intro b
    obtain ⟨t, ht⟩ := walsh_const_one_dvd b
    obtain ⟨u, hu⟩ := two_pow_dvd_of_le hlen
    exact ⟨u * t, by rw [ht, hu, Int.mul_assoc]⟩
  have hdvd2 : (2 : Int) ^ (ds.length + 1) ∣ (-2) * diffs ds (walsh (fun x => g x / 2)) a := by
    obtain ⟨z, hz⟩ := diffs_walsh_dvd ds (fun x => g x / 2) a
    rw [hz, Int.pow_succ]
    exact ⟨-z, by int_ring⟩
  exact Int.dvd_sub hdvd1 hdvd2

/-- **Phase hierarchy.** If an odd-integer-valued `g` has `W_g ≡ 2^k (mod 2^(k+1))`, its phase
    `P(a) = W_g(a) / 2^(k+1) mod 2` has all `(k+1)`-fold differences even: `deg P ≤ k`. -/
theorem phase_degree_le {n k : Nat} (hkn : k + 2 ≤ n) (g : Vec n → Int)
    (hodd : ∀ x, g x % 2 = 1) (hres : ∀ a, walsh g a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k)
    (ds : List (Vec n)) (hlen : ds.length = k + 1) (a : Vec n) :
    diffs ds (fun b => walsh g b / (2 : Int) ^ (k + 1)) a % 2 = 0 := by
  have hM : 0 < (2 : Int) ^ (k + 1) := two_pow_pos _
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  have hrep : ∀ b, walsh g b = (2 : Int) ^ (k + 1) * (walsh g b / (2 : Int) ^ (k + 1)) -
      (-(2 : Int) ^ k) := by
    intro b; have := Int.emod_add_ediv (walsh g b) ((2 : Int) ^ (k + 1)); rw [hres b] at this
    omega
  have e := diffs_congr ds hrep a
  rw [diffs_sub, diffs_const ds hne, Int.sub_zero, diffs_mul_left] at e
  have hd := diffs_walsh_odd_dvd g hodd ds (by omega) a
  rw [e, hlen, Int.pow_succ (2 : Int) (k + 1)] at hd
  obtain ⟨t, ht⟩ := hd
  rw [Int.mul_assoc] at ht
  have := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hM) ht
  omega

/-- **Rigidity at the minimal cap.** Let `B = 2^k (2q + 1)` with `k ≥ 2` and `(B - 2)^2 < 2^n`.
    Every Boolean function with `|W_F| ≤ B` has `W_F ≡ 2^k (mod 2^(k+1))`, and its phase has no
    nonzero linear structure: there is no `h ≠ 0` and sign `ε` with
    `W_F(a) ≡ ε W_F(a + h) (mod 2^(k+2))` for all `a`. -/
theorem minimal_cap_no_linear_structure {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
    (B q : Int) (hq : 0 ≤ q) (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hgap : (B - 2) * (B - 2) < (2 : Int) ^ n) (F : Vec n → Bool)
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B) :
    (∀ a, walshBool F a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k) ∧
    ∀ h : Vec n, h ≠ zeroVec → ∀ ε : Int, (ε = 1 ∨ ε = -1) →
      ¬ ∀ a, (walshBool F a - ε * walshBool F (xorVec a h)) % (2 : Int) ^ (k + 2) = 0 := by
  have hNpos : 0 < (2 : Int) ^ n := two_pow_pos n
  have hs4 := four_le_two_pow hk2
  have hgap2 := tierA_gap (n := n) hk2 hkn B q hB hgap
  have hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
      (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
      (2 : Int) ^ (2 * n) := by
    rw [(energyA_key (n := n) (k := k) (by omega) (by omega) B).2, two_sq_pow]
    exact Int.mul_lt_mul_of_pos_left (by omega) hNpos
  have hres := unconstrained_exact_residue (n := n) (k := k) hk2 (by omega) F B q hq hB hgap
    hcap hEk
  refine ⟨hres, fun h hh ε hε hst => ?_⟩
  have e1 : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ, Int.mul_comm]
  have e2 : (2 : Int) ^ (k + 2) = 4 * (2 : Int) ^ k := by
    rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc, Int.mul_comm]; rfl
  have := phase_pairing (fun x => sign (F x)) (fun x => sign_mod2 _) ((2 : Int) ^ k) B
    (two_pow_pos k) hcap (fun a => by rw [← e1]; exact hres a) h hh ε hε
    (fun a => by rw [← e2]; exact hst a)
  have hsq := sq_sub_expand B 2
  have hBpos : 0 ≤ B := by have := hcap zeroVec; omega
  have hm := Int.mul_le_mul_of_nonneg_right hs4 hBpos
  omega

/-- **The affine case (Hou's even rounding, re-derived).** Let `B = 2 (2q + 1)` with
    `(B - 2)^2 < 2^n` and `n ≥ 3`. Then no Boolean function has `|W_F| ≤ B`: even-weight spectra
    are `≡ 0 mod 4`, and odd-weight spectra center to an odd-valued function below Parseval. -/
theorem covering_radius_affine_case {n : Nat} (hn : 3 ≤ n) (B q : Int)
    (hB : B = 2 * (2 * q + 1)) (hgap : (B - 2) * (B - 2) < (2 : Int) ^ n) (F : Vec n → Bool) :
    ¬ ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B := by
  intro hcap
  have hNpos : 0 < (2 : Int) ^ n := two_pow_pos n
  have hpar : ∀ a, (walshBool F a - walshBool F zeroVec) % 4 = 0 := by
    intro a
    obtain ⟨k, hk⟩ := diffs_walshBool_dvd F [a] (by simp; omega) zeroVec
    rw [show (2 : Int) ^ ([a].length + 1) = 4 from rfl] at hk
    simp only [diffs, diff, xorVec_zero_left] at hk
    omega
  -- an odd-valued `g` with `|W_g| ≤ B - 2` contradicts Parseval
  have below : ∀ g : Vec n → Int, (∀ x, g x % 2 = 1) →
      (∀ a, -(B - 2) ≤ walsh g a ∧ walsh g a ≤ B - 2) → False := by
    intro g hodd hcap'
    have hY := walsh_parseval g
    have hG : (2 : Int) ^ n ≤ sumVecs (fun x => g x * g x) := by
      have := sumVecs_mono (fun x => one_le_sq_of_odd (hodd x))
      rw [sumVecs_const, Int.mul_one] at this; exact this
    have hup := sumVecs_mono (fun a => sq_le_of_abs_le (hcap' a).1 (hcap' a).2)
    rw [sumVecs_const, hY] at hup
    have h1 := Int.mul_le_mul_of_nonneg_left hG (Int.le_of_lt hNpos)
    have h2 := Int.mul_lt_mul_of_pos_left hgap hNpos
    omega
  by_cases hc : walshBool F zeroVec % 4 = 0
  · apply below (fun x => sign (F x)) (fun x => sign_mod2 _)
    intro a; have := hpar a; have := hcap a
    show -(B - 2) ≤ walshBool F a ∧ walshBool F a ≤ B - 2
    omega
  · have hm2 : ∀ a, walshBool F a % 4 = 2 := by
      intro a
      have h0 := diffs_walshBool_dvd F [] (by simp; omega) zeroVec
      rw [show (2 : Int) ^ (([] : List (Vec n)).length + 1) = 2 from rfl] at h0
      obtain ⟨k, hk⟩ := h0
      simp only [diffs] at hk
      have := hpar a; omega
    obtain ⟨c, κ, hκ, ht⟩ := affine_phase hn F hm2 (B % 8) (by omega)
    apply below (fun x => κ * sign (F (xorVec x c)) - 2 * (if isZeroVec x then 1 else 0))
    · intro x
      rcases hκ with rfl | rfl <;> cases F (xorVec x c) <;> cases isZeroVec x <;> decide
    · intro a
      rw [walsh_centered, walshBool_shift_input]
      have h6 := ht a
      have hca := hcap a
      revert h6
      rcases hκ with rfl | rfl <;> cases dot c a <;> intro h6 <;>
        simp only [sign, Bool.false_eq_true, ↓reduceIte] at h6 ⊢ <;> omega

/-- **Classical bound, every odd dimension.** For every `m ≥ 3`, no Boolean function on
    `n = 2m + 1` variables has nonlinearity above `parsevalBalNL m`, the even rounding of
    `2^(n-1) - 2^(n/2-1)` (Hou, IEEE Trans. Inf. Theory 43, 1997). -/
theorem covering_radius_classical {m : Nat} (hm : 3 ≤ m) :
    ∀ F : Vec (2 * m + 1) → Bool, ¬ hasNonlinearityAtLeast (2 * m + 1) F (parsevalBalNL m + 1) := by
  intro F hnl
  have h1 : sqrtStep m * sqrtStep m < 2 ^ (2 * m - 3) :=
    (sq_lt_iff_le_sqrtStep (by omega) _).mpr (Nat.le_refl _)
  have h1' : (sqrtStep m : Int) * (sqrtStep m : Int) < (2 : Int) ^ (2 * m - 3) := by
    exact_mod_cast h1
  have hN : (2 : Int) ^ (2 * m + 1) = 16 * (2 : Int) ^ (2 * m - 3) := by
    have : 2 * m + 1 = 4 + (2 * m - 3) := by omega
    rw [this, int_pow_add]; rfl
  have hsq : (4 * (sqrtStep m : Int) + 2 - 2) * (4 * (sqrtStep m : Int) + 2 - 2) =
      16 * ((sqrtStep m : Int) * (sqrtStep m : Int)) := by
    rw [show 4 * (sqrtStep m : Int) + 2 - 2 = 4 * (sqrtStep m : Int) by omega, Int.mul_assoc,
      Int.mul_left_comm (sqrtStep m : Int) 4, ← Int.mul_assoc]
    rfl
  have hcap := abs_walshBool_le_of_nl F (parsevalBalNL m + 1) (4 * (sqrtStep m : Int) + 2) hnl
    (by unfold parsevalBalNL; rw [Int.pow_succ]; omega)
  exact covering_radius_affine_case (by omega) (4 * (sqrtStep m : Int) + 2) (sqrtStep m : Int)
    (by omega) (by rw [hsq, hN]; exact Int.mul_lt_mul_of_pos_left h1' (by decide)) F hcap

/-- `n = 7`: every Boolean function on 7 variables has nonlinearity `≤ 56` (Mykkeltveit, 1980). -/
theorem covering_radius_7 : ∀ F : Vec 7 → Bool, ¬ hasNonlinearityAtLeast 7 F 57 := fun F hnl =>
  covering_radius_two_step (fun z => odd_two_pow_ne_sq 3 z) (by decide) 12 1 (by decide)
    (by decide) (by decide) F (fun a => by
      have := abs_walshBool_le_of_nl F 57 14 hnl (by decide) a; omega)

/-- `n = 13`: `ρ(1, 13) ≤ 4048` (Hou's bound `4050`). -/
theorem covering_radius_13 : ∀ F : Vec 13 → Bool, ¬ hasNonlinearityAtLeast 13 F 4049 := fun F hnl =>
  covering_radius_two_step (fun z => odd_two_pow_ne_sq 6 z) (by decide) 92 11 (by decide)
    (by decide) (by decide) F (fun a => by
      have := abs_walshBool_le_of_nl F 4049 94 hnl (by decide) a; omega)

/-- `n = 17`: `ρ(1, 17) ≤ 65352` (Hou's bound `65354`). -/
theorem covering_radius_17 : ∀ F : Vec 17 → Bool, ¬ hasNonlinearityAtLeast 17 F 65353 := fun F hnl =>
  covering_radius_two_step (fun z => odd_two_pow_ne_sq 8 z) (by decide) 364 45 (by decide)
    (by decide) (by decide) F (fun a => by
      have := abs_walshBool_le_of_nl F 65353 366 hnl (by decide) a; omega)

/-- `n = 29`: `ρ(1, 29) ≤ 268423868` (Hou's bound `268423870`). -/
theorem covering_radius_29 : ∀ F : Vec 29 → Bool,
    ¬ hasNonlinearityAtLeast 29 F 268423869 := fun F hnl =>
  covering_radius_two_step (fun z => odd_two_pow_ne_sq 14 z) (by decide) 23172 2896 (by decide)
    (by decide) (by decide) F (fun a => by
      have := abs_walshBool_le_of_nl F 268423869 23174 hnl (by decide) a; omega)

/-- `n = 35`: `ρ(1, 35) ≤ 17179776500` (Hou's bound `17179776502`). -/
theorem covering_radius_35 : ∀ F : Vec 35 → Bool,
    ¬ hasNonlinearityAtLeast 35 F 17179776501 := fun F hnl =>
  covering_radius_two_step (fun z => odd_two_pow_ne_sq 17 z) (by decide) 185364 23170 (by decide)
    (by decide) (by decide) F (fun a => by
      have := abs_walshBool_le_of_nl F 17179776501 185366 hnl (by decide) a; omega)

/-! ## Section 9. Spectral geometry and arithmetic rigidity (monograph, tranche 1)

  Formalizes the following results of *Spectral Geometry and Arithmetic Rigidity of Boolean
  Functions* (working edition, 29 November 2026):

    * Theorem 3.1 (directional phase rigidity), in exact integer form: `directional_rigidity`.
    * Identity (2.1) and Theorem 4.2 (exact two-budget identity), with the descent
      inequality (2.2): `aligned_identity`, `two_budget_identity`, `descent_inequality`.
    * Theorem 7.1 (quantized local energy): `local_energy_quantized`.
    * Lemma 1.1 (Walsh inversion and convolution) and Theorem 11.1 (master convolution
      equation): `walsh_walsh`, `walsh_conv`, `master_convolution`.
-/

/-! ### 9.1 Directional phase rigidity (Theorem 3.1) -/

/-- Number of frequencies `a` at which the phase pairs with `a + h` with sign `ε`. -/
def agreeCount {n : Nat} (g : Vec n → Int) (s : Int) (h : Vec n) (ε : Int) : Int :=
  sumVecs (fun a => if (walsh g a - ε * walsh g (xorVec a h)) % (4 * s) = 0 then 1 else 0)

theorem s_le_of_res {s B w : Int} (hs : 0 < s) (hc : -B ≤ w ∧ w ≤ B)
    (hr : w % (2 * s) = s) : s ≤ B := by
  have er := Int.emod_add_ediv w (2 * s)
  rw [hr] at er
  generalize w / (2 * s) = q at er
  by_cases hq : 0 ≤ q
  · have := Int.mul_nonneg (show 0 ≤ 2 * s by omega) hq
    omega
  · have : 2 * s * q ≤ 2 * s * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- Pointwise charge: `s D² ≤ (B - s)(2B² - w₁² - w₂²) + 4 s B² [pair disagrees]`. -/
theorem dir_point {s B w1 w2 ε : Int} (hs : 0 < s) (hsB : s ≤ B) (hε : ε = 1 ∨ ε = -1)
    (h1 : -B ≤ w1 ∧ w1 ≤ B) (h2 : -B ≤ w2 ∧ w2 ≤ B) (hr : w1 % (2 * s) = s) :
    s * ((w1 - ε * w2) * (w1 - ε * w2)) ≤
      (B - s) * (2 * (B * B) - w1 * w1 - w2 * w2) +
      4 * s * (B * B) * (1 - (if (w1 - ε * w2) % (4 * s) = 0 then 1 else 0)) := by
  have hq1 := sq_le_of_abs_le h1.1 h1.2
  have hq2 := sq_le_of_abs_le h2.1 h2.2
  have hnn : 0 ≤ (B - s) * (2 * (B * B) - w1 * w1 - w2 * w2) :=
    Int.mul_nonneg (by omega) (by omega)
  by_cases hd : (w1 - ε * w2) % (4 * s) = 0
  · simp only [hd, ↓reduceIte, Int.sub_self, Int.mul_zero, Int.add_zero]
    obtain ⟨_, hA, hB⟩ := pair_point hs hε h1 h2 hr hd
    generalize iabs (w1 - ε * w2) = δ at hA hB
    generalize (w1 - ε * w2) * (w1 - ε * w2) = D2 at hA hB ⊢
    have m1 := Int.mul_le_mul_of_nonneg_left hB (show 0 ≤ s by omega)
    have m2 : (B - s) * (2 * s * δ) ≤ (B - s) * (2 * (B * B) - w1 * w1 - w2 * w2) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have e : s * (2 * (B - s) * δ) = (B - s) * (2 * s * δ) := by int_ring
    omega
  · simp only [hd, ↓reduceIte, Int.sub_zero, Int.mul_one]
    have hD : -(2 * B) ≤ w1 - ε * w2 ∧ w1 - ε * w2 ≤ 2 * B := by
      rcases hε with rfl | rfl <;> constructor <;> omega
    have hsq := sq_le_of_abs_le hD.1 hD.2
    have m := Int.mul_le_mul_of_nonneg_left hsq (show 0 ≤ s by omega)
    have e : s * (2 * B * (2 * B)) = 4 * s * (B * B) := by int_ring
    omega

/-- **Theorem 3.1 (directional phase rigidity), exact integer form.** Let `g` be odd-integer
    valued with `W_g ≡ s (mod 2s)` and `|W_g| ≤ B`. For every `h ≠ 0` and sign `ε`, if the
    phase pairs `a` with `a + h` (i.e. `W(a) ≡ ε W(a+h) (mod 4s)`) at `A` frequencies, then
      `s N² ≤ (B - s)(N B² - N²) + 2 s B² (N - A)`,   `N = 2^n`.
    With `A = N` this is the linear-structure obstruction `N + sB ≤ B²`; dividing by `N` and
    optimizing `ε` gives the monograph's `|R_P(h)| ≤ E / (sB)`. -/
theorem directional_rigidity {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1)
    (s B : Int) (hs : 0 < s)
    (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B)
    (hres : ∀ a, walsh g a % (2 * s) = s)
    (h : Vec n) (hh : h ≠ zeroVec) (ε : Int) (hε : ε = 1 ∨ ε = -1) :
    s * ((2 : Int) ^ n * (2 : Int) ^ n) ≤
      (B - s) * ((2 : Int) ^ n * (B * B) - (2 : Int) ^ n * (2 : Int) ^ n) +
      2 * s * (B * B) * ((2 : Int) ^ n - agreeCount g s h ε) := by
  have hsB := s_le_of_res hs (hcap zeroVec) (hres zeroVec)
  have hpt := sumVecs_mono (fun a => dir_point hs hsB hε (hcap a) (hcap (xorVec a h)) (hres a))
  have hL : sumVecs (fun a => s * ((walsh g a - ε * walsh g (xorVec a h)) *
      (walsh g a - ε * walsh g (xorVec a h)))) =
      s * sumVecs (fun a => (walsh g a - ε * walsh g (xorVec a h)) *
        (walsh g a - ε * walsh g (xorVec a h))) := sumVecs_mul_left _ _
  have hR : sumVecs (fun a => (B - s) * (2 * (B * B) - walsh g a * walsh g a -
      walsh g (xorVec a h) * walsh g (xorVec a h)) +
      4 * s * (B * B) * (1 - (if (walsh g a - ε * walsh g (xorVec a h)) % (4 * s) = 0
        then 1 else 0))) =
      (B - s) * ((2 : Int) ^ n * (2 * (B * B)) - sumVecs (fun a => walsh g a * walsh g a) -
        sumVecs (fun a => walsh g a * walsh g a)) +
      4 * s * (B * B) * ((2 : Int) ^ n - agreeCount g s h ε) := by
    rw [sumVecs_add, sumVecs_mul_left, sumVecs_mul_left]
    have e1 : sumVecs (fun a => 2 * (B * B) - walsh g a * walsh g a -
        walsh g (xorVec a h) * walsh g (xorVec a h)) =
        (2 : Int) ^ n * (2 * (B * B)) - sumVecs (fun a => walsh g a * walsh g a) -
          sumVecs (fun a => walsh g a * walsh g a) := by
      rw [sumVecs_sub, sumVecs_sub, sumVecs_const,
        sumVecs_xor_shift h (fun a => walsh g a * walsh g a)]
    have e2 : sumVecs (fun a => 1 - (if (walsh g a - ε * walsh g (xorVec a h)) % (4 * s) = 0
        then (1 : Int) else 0)) = (2 : Int) ^ n - agreeCount g s h ε := by
      rw [sumVecs_sub, sumVecs_const, Int.mul_one]; rfl
    rw [e1, e2]
  rw [hL, hR] at hpt
  -- Parseval for `g` and for the half-space part
  have hY := walsh_parseval g
  have hG : (2 : Int) ^ n ≤ sumVecs (fun x => g x * g x) := by
    have := sumVecs_mono (fun x => one_le_sq_of_odd (hodd x))
    rw [sumVecs_const, Int.mul_one] at this; exact this
  have hDw : ∀ a, walsh g a - ε * walsh g (xorVec a h) =
      walsh (fun x => g x * (1 - ε * sign (dot h x))) a := by
    intro a; rw [walsh_shift]; unfold walsh
    rw [← sumVecs_mul_left, ← sumVecs_sub]; apply sumVecs_congr; intro x; int_ring
  have hZ : sumVecs (fun a => (walsh g a - ε * walsh g (xorVec a h)) *
      (walsh g a - ε * walsh g (xorVec a h))) =
      (2 : Int) ^ n * sumVecs (fun x => (g x * (1 - ε * sign (dot h x))) *
        (g x * (1 - ε * sign (dot h x)))) := by
    rw [sumVecs_congr (fun a => by rw [hDw a]), walsh_parseval]
  have hG2 : (2 : Int) ^ n * 2 ≤ sumVecs (fun x => (g x * (1 - ε * sign (dot h x))) *
      (g x * (1 - ε * sign (dot h x)))) := by
    have hpt2 : ∀ x, 2 - 2 * ε * sign (dot h x) ≤
        (g x * (1 - ε * sign (dot h x))) * (g x * (1 - ε * sign (dot h x))) := by
      intro x
      have hg := one_le_sq_of_odd (hodd x)
      have e : (g x * (1 - ε * sign (dot h x))) * (g x * (1 - ε * sign (dot h x))) =
          (g x * g x) * ((1 - ε * sign (dot h x)) * (1 - ε * sign (dot h x))) := by int_ring
      rw [e]
      have hc : (1 - ε * sign (dot h x)) * (1 - ε * sign (dot h x)) = 2 - 2 * ε * sign (dot h x) ∧
          0 ≤ 2 - 2 * ε * sign (dot h x) := by
        rcases hε with rfl | rfl <;> cases dot h x <;> simp [sign] <;> decide
      rw [hc.1]
      have := Int.mul_le_mul_of_nonneg_right hg hc.2
      rw [Int.one_mul] at this; exact this
    have := sumVecs_mono hpt2
    rw [sumVecs_sub, sumVecs_const, sumVecs_mul_left, sum_sign_dot_ne_zero h hh] at this
    omega
  rw [hZ] at hpt
  generalize sumVecs (fun x => (g x * (1 - ε * sign (dot h x))) *
    (g x * (1 - ε * sign (dot h x)))) = G2 at hpt hG2
  generalize sumVecs (fun a => walsh g a * walsh g a) = Y at hpt hY
  generalize sumVecs (fun x => g x * g x) = G at hY hG
  generalize agreeCount g s h ε = A at hpt ⊢
  have hNpos' := two_pow_pos n
  generalize (2 : Int) ^ n = N at *
  have hNpos : 0 ≤ N := by omega
  have hYge : N * N ≤ Y := by rw [hY]; exact Int.mul_le_mul_of_nonneg_left hG (by omega)
  have hZge : N * (N * 2) ≤ N * G2 := Int.mul_le_mul_of_nonneg_left hG2 hNpos
  have m1 : s * (N * (N * 2)) ≤ s * (N * G2) := Int.mul_le_mul_of_nonneg_left hZge (by omega)
  have m2 : (B - s) * (N * (2 * (B * B)) - Y - Y) ≤ (B - s) * (N * (2 * (B * B)) - N * N - N * N) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have e1 : s * (N * (N * 2)) = 2 * (s * (N * N)) := by int_ring
  have e2 : (B - s) * (N * (2 * (B * B)) - N * N - N * N) =
      2 * ((B - s) * (N * (B * B) - N * N)) := by int_ring
  have e3 : 4 * s * (B * B) * (N - A) = 2 * (2 * s * (B * B) * (N - A)) := by int_ring
  omega

/-- The linear-structure obstruction recovered from `directional_rigidity`. -/
theorem linear_structure_from_directional {n : Nat} (g : Vec n → Int)
    (hodd : ∀ x, g x % 2 = 1) (s B : Int) (hs : 0 < s)
    (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B)
    (hres : ∀ a, walsh g a % (2 * s) = s)
    (h : Vec n) (hh : h ≠ zeroVec) (ε : Int) (hε : ε = 1 ∨ ε = -1)
    (hall : agreeCount g s h ε = (2 : Int) ^ n) :
    s * ((2 : Int) ^ n * (2 : Int) ^ n) ≤
      (B - s) * ((2 : Int) ^ n * (B * B) - (2 : Int) ^ n * (2 : Int) ^ n) := by
  have := directional_rigidity g hodd s B hs hcap hres h hh ε hε
  rw [hall, Int.sub_self, Int.mul_zero, Int.add_zero] at this; exact this

/-! ### 9.2 Aligned values and the two-budget identity (Identity (2.1), Theorem 4.2) -/

/-- **Identity (2.1)**, cleared of denominators. If `W τ = B - 4 s j` then
    `2s (Wτ - B) + (B² - W²) = 8 s j (B - s - 2 s j)`; with `B = s t`, `u = (t-1)/2`, the right
    side is `2s · 8 s j (u - j)`. -/
theorem aligned_identity (W τ B s j : Int) (hτ : τ = 1 ∨ τ = -1) (hj : W * τ = B - 4 * s * j) :
    2 * s * (W * τ - B) + (B * B - W * W) = 8 * s * j * (B - s - 2 * s * j) := by
  have hW : W * W = (W * τ) * (W * τ) := by rcases hτ with rfl | rfl <;> int_ring
  rw [hW, hj]; int_ring

/-- Walsh adjointness `∑_a W_g(a) τ(a) = ∑_x g(x) W_τ(x)`. -/
theorem walsh_adjoint {n : Nat} (g τ : Vec n → Int) :
    sumVecs (fun a => walsh g a * τ a) = sumVecs (fun x => g x * walsh τ x) := by
  unfold walsh
  have h1 : ∀ a, sumVecs (fun x => g x * sign (dot a x)) * τ a =
      sumVecs (fun x => g x * τ a * sign (dot a x)) := by
    intro a; rw [← sumVecs_mul_right]; apply sumVecs_congr; intro x; int_ring
  have h2 : ∀ x, g x * sumVecs (fun a => τ a * sign (dot x a)) =
      sumVecs (fun a => g x * τ a * sign (dot a x)) := by
    intro x; rw [← sumVecs_mul_left]; apply sumVecs_congr; intro a; rw [dot_comm]; int_ring
  rw [sumVecs_congr h1, sumVecs_congr h2, sumVecs_swap]

/-- **Theorem 4.2 (exact two-budget identity).** Let `F` be Boolean, `τ` a sign function on
    frequencies with `W_F τ ≡ B (mod 4s)`, `Q = W_τ`, and `j_a = (B - W_F(a) τ(a)) / (4s)`.
    Then, cleared of the denominator `2s`,
      `2s (‖Q‖₁ - N B) + N (B² - N)
          = 2s ∑_x (|Q(x)| - (-1)^{F(x)} Q(x)) + ∑_a 8 s j_a (B - s - 2 s j_a)`.
    The first sum is twice the `|Q|`-weight of sign disagreements; the second is the
    intermediate-level charge. -/
theorem two_budget_identity {n : Nat} (F : Vec n → Bool) (τ : Vec n → Int)
    (hτ : ∀ a, τ a = 1 ∨ τ a = -1) (s B : Int)
    (hcong : ∀ a, (B - walshBool F a * τ a) % (4 * s) = 0) :
    2 * s * (sumVecs (fun x => iabs (walsh τ x)) - (2 : Int) ^ n * B) +
        (2 : Int) ^ n * (B * B - (2 : Int) ^ n) =
      2 * s * sumVecs (fun x => iabs (walsh τ x) - sign (F x) * walsh τ x) +
        sumVecs (fun a => 8 * s * ((B - walshBool F a * τ a) / (4 * s)) *
          (B - s - 2 * s * ((B - walshBool F a * τ a) / (4 * s)))) := by
  have hpt : ∀ a, 2 * s * (walshBool F a * τ a - B) + (B * B - walshBool F a * walshBool F a) =
      8 * s * ((B - walshBool F a * τ a) / (4 * s)) *
        (B - s - 2 * s * ((B - walshBool F a * τ a) / (4 * s))) := by
    intro a
    apply aligned_identity _ _ _ _ _ (hτ a)
    have := Int.emod_add_ediv (B - walshBool F a * τ a) (4 * s)
    rw [hcong a] at this; omega
  have hsum : sumVecs (fun a => 8 * s * ((B - walshBool F a * τ a) / (4 * s)) *
      (B - s - 2 * s * ((B - walshBool F a * τ a) / (4 * s)))) =
      2 * s * (sumVecs (fun x => sign (F x) * walsh τ x) - (2 : Int) ^ n * B) +
        ((2 : Int) ^ n * (B * B) - (2 : Int) ^ n * (2 : Int) ^ n) := by
    rw [← sumVecs_congr hpt, sumVecs_add, sumVecs_mul_left, sumVecs_sub, sumVecs_sub,
      sumVecs_const, sumVecs_const, walshBool_parseval]
    have hadj := walsh_adjoint (fun x => sign (F x)) τ
    have hW : sumVecs (fun a => walshBool F a * τ a) =
        sumVecs (fun a => walsh (fun x => sign (F x)) a * τ a) := rfl
    have e : (2 : Int) ^ (2 * n) = (2 : Int) ^ n * (2 : Int) ^ n := by
      rw [show 2 * n = n + n by omega, int_pow_add]
    rw [hW, hadj, e]
  have hdef : sumVecs (fun x => iabs (walsh τ x) - sign (F x) * walsh τ x) =
      sumVecs (fun x => iabs (walsh τ x)) - sumVecs (fun x => sign (F x) * walsh τ x) :=
    sumVecs_sub _ _
  rw [hsum, hdef]
  generalize sumVecs (fun x => iabs (walsh τ x)) = L
  generalize sumVecs (fun x => sign (F x) * walsh τ x) = M
  int_ring

theorem iabs_ge_mul_sign (b : Bool) (q : Int) : sign b * q ≤ iabs q := by
  unfold iabs; cases b <;> simp only [sign] <;> split <;> omega

/-- In the setting of Theorem 4.2 with `B = s t`, `t` odd and `|W_F| ≤ B`, both budgets are
    nonnegative, giving the **descent inequality (2.2)**: `2s ‖W_τ‖₁ ≥ 2s N B - N E`,
    `E = B² - N`. -/
theorem descent_inequality {n : Nat} (F : Vec n → Bool) (τ : Vec n → Int)
    (hτ : ∀ a, τ a = 1 ∨ τ a = -1) (s B t : Int) (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1) (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hcong : ∀ a, (B - walshBool F a * τ a) % (4 * s) = 0) :
    2 * s * (2 : Int) ^ n * B - (2 : Int) ^ n * (B * B - (2 : Int) ^ n) ≤
      2 * s * sumVecs (fun x => iabs (walsh τ x)) := by
  have hid := two_budget_identity F τ hτ s B hcong
  have h1 : 0 ≤ sumVecs (fun x => iabs (walsh τ x) - sign (F x) * walsh τ x) := by
    have := sumVecs_mono (fun x => show (0 : Int) ≤ iabs (walsh τ x) - sign (F x) * walsh τ x by
      have := iabs_ge_mul_sign (F x) (walsh τ x); omega)
    rw [sumVecs_const, Int.mul_zero] at this; exact this
  have h2 : 0 ≤ sumVecs (fun a => 8 * s * ((B - walshBool F a * τ a) / (4 * s)) *
      (B - s - 2 * s * ((B - walshBool F a * τ a) / (4 * s)))) := by
    have := sumVecs_mono (fun a => show (0 : Int) ≤ 8 * s * ((B - walshBool F a * τ a) / (4 * s)) *
        (B - s - 2 * s * ((B - walshBool F a * τ a) / (4 * s))) by
      have ed := Int.emod_add_ediv (B - walshBool F a * τ a) (4 * s)
      rw [hcong a, Int.zero_add] at ed
      generalize (B - walshBool F a * τ a) / (4 * s) = j at ed ⊢
      have hc := hcap a
      have hWτ : -B ≤ walshBool F a * τ a ∧ walshBool F a * τ a ≤ B := by
        rcases hτ a with h | h <;> rw [h] <;> constructor <;> omega
      -- j ≥ 0
      have hj0 : 0 ≤ 4 * s * j := by omega
      have hj : 0 ≤ j := by
        apply Classical.byContradiction; intro hn
        have : 4 * s * j ≤ 4 * s * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      -- 2 s j ≤ B - s, since W τ ≡ B (mod 4s) excludes W τ = -B (t odd)
      have ht' := Int.emod_add_ediv t 2
      rw [ht] at ht'
      generalize t / 2 = c at ht'
      have hb : 2 * s * j ≤ B - s := by
        apply Classical.byContradiction; intro hn
        -- then 2 s j ≥ B - s + 1, and 4 s j ≤ 2B, so 2 s j ∈ (B - s, B]
        have h4 : 4 * s * j ≤ 2 * B := by omega
        have e1 : B = s * (2 * c + 1) := by rw [hB, ← ht']; int_ring
        -- 2 s j and B = s(2c+1): s(2j) ∈ (s(2c), s(2c+1)] forces 2j = 2c+1, impossible
        have hlo : s * (2 * c) < s * (2 * j) := by
          have : s * (2 * c) = B - s := by rw [e1]; int_ring
          have : s * (2 * j) = 2 * s * j := by int_ring
          omega
        have hhi : s * (2 * j) ≤ s * (2 * c + 1) := by
          have : s * (2 * j) = 2 * s * j := by int_ring
          have : 4 * s * j = 2 * (2 * s * j) := by int_ring
          omega
        have hl := Int.lt_of_mul_lt_mul_left hlo (by omega)
        have hh := Int.le_of_mul_le_mul_left hhi (by omega)
        omega
      have := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 8 * s by omega) hj) (show 0 ≤ B - s - 2 * s * j by omega)
      exact this)
    rw [sumVecs_const, Int.mul_zero] at this; exact this
  have m := Int.mul_nonneg (show 0 ≤ 2 * s by omega) h1
  have e : 2 * s * (2 : Int) ^ n * B = 2 * s * ((2 : Int) ^ n * B) := by rw [Int.mul_assoc]
  rw [e]
  generalize sumVecs (fun x => iabs (walsh τ x)) = L at hid ⊢
  generalize 2 * s * sumVecs (fun x => iabs (walsh τ x) - sign (F x) * walsh τ x) = Z at hid m
  have e2 : 2 * s * (L - (2 : Int) ^ n * B) = 2 * s * L - 2 * s * ((2 : Int) ^ n * B) := by
    rw [Int.mul_sub]
  omega

/-! ### 9.3 Quantized local energy (Theorem 7.1) -/

/-- **Theorem 7.1 (quantized energy).** For an odd-weight Boolean function on `k ≥ 3` bits,
    every Walsh value is `≡ 2 (mod 4)`, the energy units `(V² - 4)/32` are integers, and they
    sum to `q (q - 4) / 32`, `q = 2^k`; cleared: `∑_j (V(j)² - 4) = q² - 4q`. -/
theorem local_energy_quantized {k : Nat} (hk : 3 ≤ k) (p : Vec k → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) :
    (∀ j, walshBool p j % 4 = 2 ∧ (32 : Int) ∣ walshBool p j * walshBool p j - 4) ∧
    sumVecs (fun j => walshBool p j * walshBool p j - 4) =
      (2 : Int) ^ k * (2 : Int) ^ k - 4 * (2 : Int) ^ k := by
  constructor
  · intro j
    have h4 : ¬ (4 : Int) ∣ walshBool p j := fun h =>
      hodd ((walshBool_dvd_four_iff_even_wt (by omega) p j).mp h)
    have h2 : (2 : Int) ∣ walshBool p j := by
      have := diffs_walshBool_dvd p [] (by simp; omega) j
      simpa using this
    have hm : walshBool p j % 4 = 2 := by omega
    refine ⟨hm, ?_⟩
    have ed := Int.emod_add_ediv (walshBool p j) 4
    rw [hm] at ed
    generalize walshBool p j / 4 = m at ed
    rw [← ed]
    -- (2 + 4m)^2 - 4 = 16 m (m + 1), and m (m + 1) is even
    have e : (2 + 4 * m) * (2 + 4 * m) - 4 = 16 * (m * (m + 1)) := by int_ring
    rw [e]
    have hev : (2 : Int) ∣ m * (m + 1) := by
      rcases (show m % 2 = 0 ∨ m % 2 = 1 by omega) with h | h
      · obtain ⟨c, hc⟩ : (2 : Int) ∣ m := Int.dvd_of_emod_eq_zero h
        exact ⟨c * (m + 1), by rw [hc]; int_ring⟩
      · have : (m + 1) % 2 = 0 := by omega
        obtain ⟨c, hc⟩ : (2 : Int) ∣ m + 1 := Int.dvd_of_emod_eq_zero this
        exact ⟨m * c, by rw [hc]; int_ring⟩
    obtain ⟨c, hc⟩ := hev
    exact ⟨c, by rw [hc]; int_ring⟩
  · rw [sumVecs_sub, sumVecs_const, walshBool_parseval]
    have e : (2 : Int) ^ (2 * k) = (2 : Int) ^ k * (2 : Int) ^ k := by
      rw [show 2 * k = k + k by omega, int_pow_add]
    rw [e]; int_ring

/-! ### 9.4 Walsh inversion, convolution and the master equation (Lemma 1.1, Theorem 11.1) -/

theorem sum_sign_dot_left {n : Nat} (z : Vec n) :
    sumVecs (fun a => sign (dot a z)) = if isZeroVec z then (2 : Int) ^ n else 0 := by
  by_cases hz : isZeroVec z = true
  · rw [(isZeroVec_true_iff z).mp hz]
    simp only [isZeroVec_zero, ↓reduceIte]
    have : ∀ a : Vec n, sign (dot a zeroVec) = 1 := fun a => by rw [dot_zero_right]; rfl
    rw [sumVecs_congr this, sumVecs_const, Int.mul_one]
  · have hne : z ≠ zeroVec := fun h => hz ((isZeroVec_true_iff z).mpr h)
    have hz' : isZeroVec z = false := by cases h : isZeroVec z <;> simp_all
    rw [hz']; simp only [Bool.false_eq_true, ↓reduceIte]
    have := sum_sign_dot_ne_zero z hne
    rw [← this]; apply sumVecs_congr; intro a; rw [dot_comm]

theorem sumVecs_delta_fun {n : Nat} (f : Vec n → Int) :
    sumVecs (fun y => if isZeroVec y then f y else 0) = f zeroVec := by
  have : ∀ y : Vec n, (if isZeroVec y then f y else 0) =
      (if isZeroVec y then f zeroVec else 0) := by
    intro y
    by_cases hy : isZeroVec y = true
    · rw [(isZeroVec_true_iff y).mp hy]
    · have : isZeroVec y = false := by cases h : isZeroVec y <;> simp_all
      rw [this]; rfl
  rw [sumVecs_congr this, sumVecs_delta_zero]

/-- **Walsh inversion** (Lemma 1.1): `W_{W_g} = N g`. -/
theorem walsh_walsh {n : Nat} (g : Vec n → Int) (x : Vec n) :
    walsh (walsh g) x = (2 : Int) ^ n * g x := by
  unfold walsh
  have h1 : ∀ a, sumVecs (fun y => g y * sign (dot a y)) * sign (dot x a) =
      sumVecs (fun y => g y * sign (dot a (xorVec y x))) := by
    intro a; rw [← sumVecs_mul_right]; apply sumVecs_congr; intro y
    rw [dot_xor_right, sign_xor, dot_comm x a]; int_ring
  rw [sumVecs_congr h1, sumVecs_swap]
  have h2 : ∀ y, sumVecs (fun a => g y * sign (dot a (xorVec y x))) =
      g y * (if isZeroVec (xorVec y x) then (2 : Int) ^ n else 0) := by
    intro y; rw [sumVecs_mul_left, sum_sign_dot_left]
  rw [sumVecs_congr h2]
  have h3 := sumVecs_xor_shift x
    (fun y => g y * (if isZeroVec (xorVec y x) then (2 : Int) ^ n else 0))
  rw [← h3]
  have h4 : ∀ y, g (xorVec y x) * (if isZeroVec (xorVec (xorVec y x) x) then (2 : Int) ^ n else 0) =
      if isZeroVec y then g (xorVec y x) * (2 : Int) ^ n else 0 := by
    intro y
    rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
    split <;> simp
  rw [sumVecs_congr h4, sumVecs_delta_fun, xorVec_zero_left, Int.mul_comm]

/-- Autoconvolution `(V * V)(a) = ∑_y V(y) V(y + a)`. -/
def conv {n : Nat} (V : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun y => V y * V (xorVec y a))

/-- **Convolution law** (Lemma 1.1): `W_{V*V} = W_V²`. -/
theorem walsh_conv {n : Nat} (V : Vec n → Int) (x : Vec n) :
    walsh (conv V) x = walsh V x * walsh V x := by
  unfold walsh conv
  have h1 : ∀ a, sumVecs (fun y => V y * V (xorVec y a)) * sign (dot x a) =
      sumVecs (fun y => V y * (V (xorVec y a) * sign (dot x a))) := by
    intro a; rw [← sumVecs_mul_right]; apply sumVecs_congr; intro y; int_ring
  rw [sumVecs_congr h1, sumVecs_swap]
  have h2 : ∀ y, sumVecs (fun a => V y * (V (xorVec y a) * sign (dot x a))) =
      V y * sign (dot x y) * sumVecs (fun b => V b * sign (dot x b)) := by
    intro y
    rw [sumVecs_mul_left, Int.mul_assoc]
    congr 1
    have hs := sumVecs_xor_shift y (fun a => V (xorVec y a) * sign (dot x a))
    rw [← hs, ← sumVecs_mul_left]; apply sumVecs_congr; intro b
    rw [xorVec_comm b y, ← xorVec_assoc, xorVec_self, xorVec_zero_left, xorVec_comm y b,
      dot_xor_right, sign_xor]
    have := sign_sq (dot x y)
    calc V b * (sign (dot x b) * sign (dot x y))
        = V b * sign (dot x b) * sign (dot x y) := by int_ring
      _ = sign (dot x y) * (V b * sign (dot x b)) := by int_ring
  rw [sumVecs_congr h2, sumVecs_mul_right]

theorem sq_eq_sq_pos {x N : Int} (h : x * x = N * N) : x = N ∨ x = -N := by
  have e : (x - N) * (x + N) = 0 := by
    have : (x - N) * (x + N) = x * x - N * N := by int_ring
    omega
  rcases Int.mul_eq_zero.mp e with h | h
  · left; omega
  · right; omega

/-- **Theorem 11.1 (master convolution equation).** An integer field `V` on `F_2^n` is the
    Walsh spectrum of a Boolean function iff `V * V = N² δ₀`. -/
theorem master_convolution {n : Nat} (V : Vec n → Int) :
    (∃ F : Vec n → Bool, ∀ a, V a = walshBool F a) ↔
      ∀ a, conv V a = if isZeroVec a then (2 : Int) ^ n * (2 : Int) ^ n else 0 := by
  have hNpos : 0 < (2 : Int) ^ n := two_pow_pos n
  constructor
  · rintro ⟨F, hF⟩ a
    have hV : V = walshBool F := funext hF
    -- W_V = N sign F, so W_{V*V} = N² everywhere
    have hWV : ∀ x, walsh V x * walsh V x = (2 : Int) ^ n * (2 : Int) ^ n := by
      intro x
      rw [hV]
      show walsh (walsh (fun y => sign (F y))) x * walsh (walsh (fun y => sign (F y))) x = _
      rw [walsh_walsh]
      have := sign_sq (F x)
      calc (2 : Int) ^ n * sign (F x) * ((2 : Int) ^ n * sign (F x))
          = (2 : Int) ^ n * (2 : Int) ^ n * (sign (F x) * sign (F x)) := by int_ring
        _ = _ := by rw [this, Int.mul_one]
    have hWW := walsh_walsh (conv V) a
    have hc : walsh (walsh (conv V)) a = walsh (fun _ => (2 : Int) ^ n * (2 : Int) ^ n) a := by
      unfold walsh; apply sumVecs_congr; intro x
      rw [show sumVecs (fun y => conv V y * sign (dot x y)) = walsh (conv V) x from rfl,
        walsh_conv, hWV]
    rw [hc] at hWW
    have hconst : walsh (fun _ => (2 : Int) ^ n * (2 : Int) ^ n) a =
        (2 : Int) ^ n * (2 : Int) ^ n * (if isZeroVec a then (2 : Int) ^ n else 0) := by
      unfold walsh; rw [sumVecs_mul_left]
      congr 1
      rw [← sum_sign_dot_left]; apply sumVecs_congr; intro x; rw [dot_comm]
    rw [hconst] at hWW
    by_cases ha : isZeroVec a = true
    · rw [ha] at hWW ⊢; simp only [↓reduceIte] at hWW ⊢
      have e : (2 : Int) ^ n * (2 : Int) ^ n * (2 : Int) ^ n =
          (2 : Int) ^ n * ((2 : Int) ^ n * (2 : Int) ^ n) := by int_ring
      rw [e] at hWW
      exact (Int.eq_of_mul_eq_mul_left (by omega) hWW).symm
    · have ha' : isZeroVec a = false := by cases h : isZeroVec a <;> simp_all
      rw [ha'] at hWW ⊢; simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero] at hWW ⊢
      have := Int.mul_eq_zero.mp hWW.symm
      omega
  · intro hc
    -- W_{V*V} = N² everywhere, so W_V = ± N
    have hsq : ∀ x, walsh V x * walsh V x = (2 : Int) ^ n * (2 : Int) ^ n := by
      intro x
      rw [← walsh_conv]
      unfold walsh
      rw [sumVecs_congr (fun a => by rw [hc a])]
      have : ∀ a : Vec n, (if isZeroVec a then (2 : Int) ^ n * (2 : Int) ^ n else 0) *
          sign (dot x a) = if isZeroVec a then (2 : Int) ^ n * (2 : Int) ^ n * sign (dot x a) else 0 := by
        intro a; split <;> simp
      rw [sumVecs_congr this, sumVecs_delta_fun, dot_zero_right,
        show sign false = 1 from rfl, Int.mul_one]
    refine ⟨fun x => decide (walsh V x < 0), fun a => ?_⟩
    have hpt : ∀ x, walsh V x = (2 : Int) ^ n * sign (decide (walsh V x < 0)) := by
      intro x
      rcases sq_eq_sq_pos (hsq x) with h | h
      · rw [h, decide_eq_false (show ¬ ((2 : Int) ^ n < 0) by omega)]
        show _ = _ * 1; rw [Int.mul_one]
      · rw [h, decide_eq_true (show -(2 : Int) ^ n < 0 by omega)]
        show _ = _ * (-1); rw [Int.mul_neg, Int.mul_one]
    have hinv := walsh_walsh V a
    have : walsh (walsh V) a = (2 : Int) ^ n * walshBool (fun x => decide (walsh V x < 0)) a := by
      show sumVecs (fun x => walsh V x * sign (dot a x)) =
        (2 : Int) ^ n * sumVecs (fun x => sign (decide (walsh V x < 0)) * sign (dot a x))
      rw [← sumVecs_mul_left]; apply sumVecs_congr; intro x
      have e := congrArg (· * sign (dot a x)) (hpt x)
      simp only at e
      rw [e]; int_ring
    rw [this] at hinv
    exact (Int.eq_of_mul_eq_mul_left (by omega) hinv).symm

/-! ### 9.5 Minimal-cap residue for odd-integer-valued functions (Theorem 2.1)

  The residue cascade only uses two properties of a spectrum `W`: Lemma 1.2
  (`2^(r+1)` divides every `r`-fold difference, `r < n`) and the Parseval floor
  `∑ W² ≥ N²`. Both hold for `W_g`, `g` odd-integer valued, so we run the cascade abstractly. -/

/-- Lemma 1.2 divisibility as a hypothesis on an abstract spectrum. -/
def LemmaOneTwo {n : Nat} (W : Vec n → Int) : Prop :=
  ∀ ds : List (Vec n), ds.length + 1 ≤ n → ∀ a, (2 : Int) ^ (ds.length + 1) ∣ diffs ds W a

theorem lemmaOneTwo_walsh_odd {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1) :
    LemmaOneTwo (walsh g) :=
  fun ds hlen a => diffs_walsh_odd_dvd g hodd ds hlen a

theorem parseval_floor_odd {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1) :
    (2 : Int) ^ (2 * n) ≤ sumVecs (fun a => walsh g a * walsh g a) := by
  rw [walsh_parseval, two_sq_pow]
  have := sumVecs_mono (fun x => one_le_sq_of_odd (hodd x))
  rw [sumVecs_const, Int.mul_one] at this
  exact Int.mul_le_mul_of_nonneg_left this (by have := two_pow_pos n; omega)

theorem cas_mod4 {n : Nat} (hn : 2 ≤ n) (W : Vec n → Int) (hW : LemmaOneTwo W)
    (b : Vec n) : W b % 2 = 0 ∧ W b % 4 = W zeroVec % 4 := by
  have h0 : (2 : Int) ^ (0 + 1) ∣ W b := hW [] (by simp; omega) b
  have h1 : (2 : Int) ^ (0 + 1 + 1) ∣ W zeroVec - W (xorVec zeroVec b) :=
    hW [b] (by simp; omega) zeroVec
  rw [xorVec_zero_left] at h1
  have e0 : (2 : Int) ^ (0 + 1) = 2 := rfl
  have e1 : (2 : Int) ^ (0 + 1 + 1) = 4 := rfl
  rw [e0] at h0; rw [e1] at h1
  obtain ⟨u, hu⟩ := h0; obtain ⟨v, hv⟩ := h1
  constructor <;> omega

theorem cas_quotient_deg {n j : Nat} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (W : Vec n → Int) (hW : LemmaOneTwo W)
    (hdiv : ∀ a, (2 : Int) ^ j ∣ W a) (c : Int) :
    ∀ ds : List (Vec n), ds.length = j → ∀ a,
      diffs ds (fun b => W b / (2 : Int) ^ j + c) a % 2 = 0 := by
  intro ds hlen a
  let m : Int := (2 : Int) ^ j
  have hm : 0 < m := two_pow_pos j
  have hne : ds ≠ [] := by intro h; simp [h] at hlen; omega
  have hrepr : ∀ b, m * (W b / m + c) = W b + m * c := by
    intro b
    obtain ⟨t, ht⟩ := hdiv b
    have hdiv_eq : W b / m = t := by
      rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
    rw [hdiv_eq, Int.mul_add, ht]
  have e := diffs_mul_left ds m (fun b => W b / m + c) a
  have hadd : ∀ b, W b + m * c = W b - (-(m * c)) := fun b => by omega
  rw [diffs_congr ds hrepr a, diffs_congr ds hadd a, diffs_sub,
      diffs_const ds hne (-(m * c)) a, Int.sub_zero] at e
  obtain ⟨z, hz⟩ := hW ds (by omega) a
  rw [hlen, Int.pow_succ] at hz
  have hz' : m * diffs ds (fun b => W b / m + c) a = m * (2 * z) := by
    rw [← e, hz]; dsimp only [m]; rw [Int.mul_assoc]
  have heq := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hm) hz'
  rw [heq]; omega

theorem cas_step {n j : Nat} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n)
    (W : Vec n → Int) (hW : LemmaOneTwo W)
    (hen : (2 : Int) ^ (2 * n) ≤ sumVecs (fun a => W a * W a))
    (B : Int) (hBm : (2 : Int) ^ j ≤ B)
    (hcap : ∀ a, -B ≤ W a ∧ W a ≤ B)
    (hdiv : ∀ a, (2 : Int) ^ j ∣ W a)
    (hBdiv : (2 : Int) ^ (j + 1) ∣ B)
    (hE : ((2 : Int) ^ n - (2 : Int) ^ (n - (j - 1))) * (B * B) +
          (2 : Int) ^ (n - (j - 1)) * ((B - (2 : Int) ^ j) * (B - (2 : Int) ^ j)) <
          (2 : Int) ^ (2 * n)) :
    ∀ a, (2 : Int) ^ (j + 1) ∣ W a := by
  let m : Int := (2 : Int) ^ j
  have hm : 0 < m := two_pow_pos j
  have h2m : (2 : Int) ^ (j + 1) = 2 * m := by rw [Int.pow_succ, Int.mul_comm]
  by_cases hall : ∀ a, (2 : Int) ^ (j + 1) ∣ W a
  · exact hall
  · exfalso
    let g : Vec n → Int := fun a => W a / m + 0
    have hlive : ∃ a, g a % 2 = 1 := by
      apply Classical.byContradiction; intro h; apply hall; intro a
      have hne : g a % 2 ≠ 1 := fun e => h ⟨a, e⟩
      obtain ⟨t, ht⟩ := hdiv a
      have hqt : W a / m = t := by
        rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
      have ht2 : t % 2 = 0 := by dsimp only [g] at hne; rw [hqt, Int.add_zero] at hne; omega
      rw [h2m, ht]
      exact ⟨t / 2, by rw [Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
    have hdeg : ∀ ds : List (Vec n), ds.length = (j - 1) + 1 → ∀ a, diffs ds g a % 2 = 0 := by
      intro ds hlen a
      exact cas_quotient_deg hj1 hjn W hW hdiv 0 ds (by omega) a
    have hrm := rm_min_distance (j - 1) g hdeg hlive
    have hdm : (2 : Int) ^ (j - 1) * (2 : Int) ^ (n - (j - 1)) = (2 : Int) ^ n := by
      rw [← int_pow_add]; congr 1; omega
    have hoc : (2 : Int) ^ (n - (j - 1)) ≤ oddCount g :=
      Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (j - 1))
    have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
      have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
      omega
    have hpt : ∀ a : Vec n,
        W a * W a ≤ B * B - (B * B - (B - m) * (B - m)) * (if g a % 2 = 1 then 1 else 0) := by
      intro a
      obtain ⟨hlo, hhi⟩ := hcap a
      by_cases hg : g a % 2 = 1
      · simp only [hg, ↓reduceIte, Int.mul_one]
        have hnd : ¬ (2 * m) ∣ W a := by
          intro h2d; obtain ⟨u, hu⟩ := h2d
          have hqt : W a / m = 2 * u := by
            have : W a = m * (2 * u) := by rw [hu, Int.mul_comm 2 m, Int.mul_assoc]
            rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
          dsimp only [g] at hg; rw [hqt, Int.add_zero] at hg; omega
        have hab := abs_le_sub_of_mod hm hlo hhi (h2m ▸ hBdiv) (hdiv a) hnd
        have hsq := sq_le_of_abs_le hab.1 hab.2
        omega
      · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        exact sq_le_of_abs_le hlo hhi
    have hsum := sumVecs_mono hpt
    rw [sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
    change sumVecs (fun a => W a * W a) ≤
      (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
    have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
    have hlin := lin_energy_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (j - 1))) (B * B) ((B - m) * (B - m))
    dsimp only [m] at hsum hmul hlin
    omega

/-- **Abstract residue cascade.** Any spectrum `W` satisfying Lemma 1.2 and `∑ W² ≥ N²`, capped
    by `B = 2^k (2q + 1)` (`2 ≤ k`, `(B - 2)² < N`, top energy inequality) has
    `W ≡ 2^k (mod 2^(k+1))` everywhere. -/
theorem abstract_exact_residue {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (W : Vec n → Int) (hW : LemmaOneTwo W)
    (hen : (2 : Int) ^ (2 * n) ≤ sumVecs (fun a => W a * W a))
    (B : Int) (q : Int) (hq : 0 ≤ q)
    (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hodd_elim : (B - 2) * (B - 2) < (2 : Int) ^ n)
    (hcap : ∀ a, -B ≤ W a ∧ W a ≤ B)
    (hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
           (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
           (2 : Int) ^ (2 * n)) :
    ∀ a : Vec n, W a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  have hBk : (2 : Int) ^ k ≤ B := by
    rw [hB]; have := two_pow_pos k
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ 2 * q + 1 by omega) (by omega : 0 ≤ (2 : Int) ^ k)
    omega
  -- Step 0: 4 ∣ W everywhere (the residue mod 4 is constant; residue 2 is below Parseval)
  have hdiv4 : ∀ a : Vec n, (4 : Int) ∣ W a := by
    have h4B : (4 : Int) ∣ B := by
      rw [hB]; have : k = 2 + (k - 2) := by omega
      rw [this, int_pow_add]; exact ⟨(2 : Int) ^ (k - 2) * (2 * q + 1), by simp [Int.mul_assoc]⟩
    by_cases h0 : W zeroVec % 4 = 0
    · intro a; have := cas_mod4 (by omega) W hW a
      exact Int.dvd_of_emod_eq_zero (by omega)
    · exfalso
      have hle : ∀ a : Vec n, W a * W a ≤ (B - 2) * (B - 2) := by
        intro a
        have hm4 := cas_mod4 (by omega) W hW a
        have hm0 := cas_mod4 (by omega) W hW zeroVec
        have hnd4 : ¬ (4 : Int) ∣ W a := by
          intro h4a; have := Int.emod_emod_of_dvd (W a) (show (4 : Int) ∣ 4 from Int.dvd_refl 4)
          obtain ⟨c, hc⟩ := h4a; omega
        have h2a : (2 : Int) ∣ W a := Int.dvd_of_emod_eq_zero hm4.1
        obtain ⟨hlo, hhi⟩ := hcap a
        have hab := abs_le_sub_of_mod (m := 2) (by decide) hlo hhi h4B h2a hnd4
        exact sq_le_of_abs_le hab.1 hab.2
      have hsum := sumVecs_mono hle
      rw [sumVecs_const] at hsum
      have hmul := Int.mul_lt_mul_of_pos_left hodd_elim (two_pow_pos n)
      have hsq : (2 : Int) ^ n * (2 : Int) ^ n = (2 : Int) ^ (2 * n) := by
        rw [← int_pow_add]; congr 1; omega
      omega
  -- Step 1: induction on j from 2 up to k
  have hdiv_all : ∀ j : Nat, 2 ≤ j → j ≤ k → ∀ a : Vec n, (2 : Int) ^ j ∣ W a := by
    intro j hj2 hjk
    induction j with
    | zero => omega
    | succ j' ih =>
      by_cases h2 : j' = 1
      · subst h2; exact hdiv4
      · have hdiv_prev := ih (by omega) (by omega)
        have hBj : (2 : Int) ^ (j' + 1) ∣ B := by
          rw [hB]; exact dvd_mul_right_of_dvd (two_pow_dvd_of_le (by omega))
        have hBm : (2 : Int) ^ j' ≤ B := by
          have : (2 : Int) ^ j' < (2 : Int) ^ k := two_pow_lt_of_lt (by omega)
          omega
        have hEj := tierA_ineq_mono (j := j') (by omega) (by omega) hkn hEk
        exact cas_step (by omega) (by omega) W hW hen B hBm hcap hdiv_prev hBj hEj
  have hdivk := hdiv_all k hk2 (Nat.le_refl k)
  -- Step 2: at j = k the shifted quotient detects `2^(k+1) ∣ W(a)`
  let m : Int := (2 : Int) ^ k
  have hm : 0 < m := two_pow_pos k
  have h2m : (2 : Int) ^ (k + 1) = 2 * m := by rw [Int.pow_succ, Int.mul_comm]
  intro a
  apply Classical.byContradiction; intro hneq
  have h2div_a : (2 * m) ∣ W a := by
    obtain ⟨t, ht⟩ := hdivk a
    rw [h2m] at hneq
    have hcases : t % 2 = 0 ∨ t % 2 = 1 := by omega
    have ht0 : t % 2 = 0 := by
      cases hcases with
      | inl h0 => exact h0
      | inr h1 =>
        have ht_odd : t = 2 * (t / 2) + 1 := by omega
        have hwa : W a = m + (2 * m) * (t / 2) := by
          conv => lhs; rw [ht, ht_odd]
          change m * (2 * (t / 2) + 1) = m + (2 * m) * (t / 2)
          rw [Int.mul_add, Int.mul_one, ← Int.mul_assoc, Int.mul_comm m 2, Int.add_comm]
        have hrem : W a % (2 * m) = m := by
          rw [hwa, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        exact False.elim (hneq hrem)
    exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
  let g : Vec n → Int := fun b => W b / m + 1
  have hlive : ∃ b, g b % 2 = 1 := by
    refine ⟨a, ?_⟩
    obtain ⟨u, hu⟩ := h2div_a
    have hqt : W a / m = 2 * u := by
      have : W a = m * (2 * u) := by rw [hu, Int.mul_comm 2 m, Int.mul_assoc]
      rw [this, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
    dsimp only [g]; rw [hqt]; omega
  have hdeg : ∀ ds : List (Vec n), ds.length = (k - 1) + 1 → ∀ b, diffs ds g b % 2 = 0 := by
    intro ds hlen b
    exact cas_quotient_deg (by omega) hkn W hW hdivk 1 ds (by omega) b
  have hrm := rm_min_distance (k - 1) g hdeg hlive
  have hdm : (2 : Int) ^ (k - 1) * (2 : Int) ^ (n - (k - 1)) = (2 : Int) ^ n := by
    rw [← int_pow_add]; congr 1; omega
  have hoc : (2 : Int) ^ (n - (k - 1)) ≤ oddCount g :=
    Int.le_of_mul_le_mul_left (by rw [hdm]; exact hrm) (two_pow_pos (k - 1))
  have hdiff_nn : 0 ≤ B * B - (B - m) * (B - m) := by
    have : (B - m) * (B - m) ≤ B * B := sq_le_of_abs_le (by omega) (by omega)
    omega
  have hpt : ∀ b : Vec n,
      W b * W b ≤ B * B - (B * B - (B - m) * (B - m)) * (if g b % 2 = 1 then 1 else 0) := by
    intro b
    obtain ⟨hlo, hhi⟩ := hcap b
    by_cases hg : g b % 2 = 1
    · simp only [hg, ↓reduceIte, Int.mul_one]
      have h2db : (2 * m) ∣ W b := by
        obtain ⟨t, ht⟩ := hdivk b
        have hqt : W b / m = t := by
          rw [ht, Int.mul_ediv_cancel_left _ (Int.ne_of_gt hm)]
        dsimp only [g] at hg; rw [hqt] at hg
        exact ⟨t / 2, by rw [ht, Int.mul_comm 2 m, Int.mul_assoc]; congr 1; omega⟩
      have hab := abs_le_sub_of_even_mod hm hlo hhi ⟨q, hB⟩ h2db
      have hsq := sq_le_of_abs_le hab.1 hab.2
      omega
    · simp only [hg, ↓reduceIte, Int.mul_zero, Int.sub_zero]
      exact sq_le_of_abs_le hlo hhi
  have hsum := sumVecs_mono hpt
  rw [sumVecs_sub, sumVecs_const, sumVecs_mul_left] at hsum
  change sumVecs (fun a => W a * W a) ≤
    (2 : Int) ^ n * (B * B) - (B * B - (B - m) * (B - m)) * oddCount g at hsum
  have hmul := Int.mul_le_mul_of_nonneg_left hoc hdiff_nn
  have hlin := lin_energy_eq ((2 : Int) ^ n) ((2 : Int) ^ (n - (k - 1))) (B * B) ((B - m) * (B - m))
  dsimp only [m] at hsum hmul hlin
  omega

/-- The `k = 1` (affine) case of the abstract cascade: with `B = 2 (2q + 1)` and `(B - 2)² < N`,
    every spectrum satisfying Lemma 1.2 and the Parseval floor is `≡ 2 (mod 4)`. -/
theorem abstract_residue_k1 {n : Nat} (hn : 2 ≤ n) (W : Vec n → Int) (hW : LemmaOneTwo W)
    (hen : (2 : Int) ^ (2 * n) ≤ sumVecs (fun a => W a * W a))
    (B q : Int) (hB : B = 2 * (2 * q + 1))
    (hgap : (B - 2) * (B - 2) < (2 : Int) ^ n)
    (hcap : ∀ a, -B ≤ W a ∧ W a ≤ B) :
    ∀ a, W a % 4 = 2 := by
  have hm0 := cas_mod4 hn W hW zeroVec
  by_cases h0 : W zeroVec % 4 = 0
  · exfalso
    have hle : ∀ a : Vec n, W a * W a ≤ (B - 2) * (B - 2) := by
      intro a
      have hm4 := cas_mod4 hn W hW a
      have h4a : (2 * 2 : Int) ∣ W a := Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨hlo, hhi⟩ := hcap a
      have hab := abs_le_sub_of_even_mod (m := 2) (by decide) hlo hhi ⟨q, hB⟩ h4a
      exact sq_le_of_abs_le hab.1 hab.2
    have hsum := sumVecs_mono hle
    rw [sumVecs_const] at hsum
    have hmul := Int.mul_lt_mul_of_pos_left hgap (two_pow_pos n)
    rw [two_sq_pow] at hen
    omega
  · intro a; have := cas_mod4 hn W hW a; omega

/-- **Theorem 2.1 (minimal-cap residue rigidity), for odd-integer-valued `g`.** Let
    `B = 2^k (2q + 1)` with `k ≥ 1`, `k + 2 ≤ n` and `(B - 2)² < N` (the minimal cap `B₀` for
    odd `n ≥ 7` satisfies these). If `|W_g| ≤ B` then `W_g(a) ≡ 2^k (mod 2^(k+1))` for all `a`. -/
theorem odd_minimal_cap_residue {n k : Nat} (hk1 : 1 ≤ k) (hkn : k + 2 ≤ n)
    (B q : Int) (hq : 0 ≤ q) (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hgap : (B - 2) * (B - 2) < (2 : Int) ^ n)
    (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1)
    (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B) :
    ∀ a, walsh g a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
  have hW := lemmaOneTwo_walsh_odd g hodd
  have hen := parseval_floor_odd g hodd
  by_cases hk : k = 1
  · subst hk
    have := abstract_residue_k1 (by omega) (walsh g) hW hen B q (by rw [hB]; rfl) hgap hcap
    intro a; exact this a
  · have hk2 : 2 ≤ k := by omega
    have hNpos : 0 < (2 : Int) ^ n := two_pow_pos n
    have hgap2 := tierA_gap (n := n) hk2 hkn B q hB hgap
    have hEk : ((2 : Int) ^ n - (2 : Int) ^ (n - (k - 1))) * (B * B) +
        (2 : Int) ^ (n - (k - 1)) * ((B - (2 : Int) ^ k) * (B - (2 : Int) ^ k)) <
        (2 : Int) ^ (2 * n) := by
      rw [(energyA_key (n := n) (k := k) (by omega) (by omega) B).2, two_sq_pow]
      exact Int.mul_lt_mul_of_pos_left (by omega) hNpos
    exact abstract_exact_residue hk2 (by omega) (walsh g) hW hen B q hq hB hgap hcap hEk

/-- Theorem 2.1 combined with Theorem 2.2 and Corollary 3.2 for odd-integer-valued `g`: at the
    minimal cap with `k ≥ 2`, the phase has degree at most `k` and no nonzero linear structure. -/
theorem odd_minimal_cap_rigidity {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
    (B q : Int) (hq : 0 ≤ q) (hB : B = (2 : Int) ^ k * (2 * q + 1))
    (hgap : (B - 2) * (B - 2) < (2 : Int) ^ n)
    (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1)
    (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B) :
    (∀ a, walsh g a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k) ∧
    (∀ ds : List (Vec n), ds.length = k + 1 → ∀ a,
      diffs ds (fun b => walsh g b / (2 : Int) ^ (k + 1)) a % 2 = 0) ∧
    ∀ h : Vec n, h ≠ zeroVec → ∀ ε : Int, (ε = 1 ∨ ε = -1) →
      ¬ ∀ a, (walsh g a - ε * walsh g (xorVec a h)) % (2 : Int) ^ (k + 2) = 0 := by
  have hres := odd_minimal_cap_residue (by omega) hkn B q hq hB hgap g hodd hcap
  refine ⟨hres, fun ds hlen a => phase_degree_le hkn g hodd hres ds hlen a,
    fun h hh ε hε hst => ?_⟩
  have hs4 := four_le_two_pow hk2
  have e1 : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ, Int.mul_comm]
  have e2 : (2 : Int) ^ (k + 2) = 4 * (2 : Int) ^ k := by
    rw [Int.pow_succ, Int.pow_succ, Int.mul_assoc, Int.mul_comm]; rfl
  have := phase_pairing g hodd ((2 : Int) ^ k) B (two_pow_pos k) hcap
    (fun a => by rw [← e1]; exact hres a) h hh ε hε (fun a => by rw [← e2]; exact hst a)
  have hsq := sq_sub_expand B 2
  have hBpos : 0 ≤ B := by have := hcap zeroVec; omega
  have hm := Int.mul_le_mul_of_nonneg_right hs4 hBpos
  omega

/-! ### 9.6 Affine flat transport and complementary coefficient parity (Lemma 1.4, Theorem 4.1)

  A frequency subspace `H` is given by an indicator closed under `+` and containing `0`; its
  size is `card H`. The annihilator `H^⊥` is described by `perpInd`. Character orthogonality
  on `H` gives `card H · |H^⊥| = N` without any dimension theory. -/

/-- `H` is a linear subspace of `F_2^n`, given by its indicator. -/
def IsSubspace {n : Nat} (H : Vec n → Bool) : Prop :=
  H zeroVec = true ∧ ∀ a b, H a = true → H b = true → H (xorVec a b) = true

/-- Number of elements of `H`. -/
def card {n : Nat} (H : Vec n → Bool) : Int := sumVecs (fun a => if H a then 1 else 0)

open Classical in
/-- Indicator of the annihilator `H^⊥ = {x : a · x = 0 for all a ∈ H}`. -/
noncomputable def perpInd {n : Nat} (H : Vec n → Bool) (x : Vec n) : Int :=
  if ∀ a, H a = true → dot a x = false then 1 else 0

theorem perpInd_cases {n : Nat} (H : Vec n → Bool) (x : Vec n) :
    perpInd H x = 0 ∨ perpInd H x = 1 := by
  unfold perpInd; split
  · right; rfl
  · left; rfl

/-- Character orthogonality on a subspace: `∑_{a ∈ H} (-1)^{a·y} = |H| · [y ∈ H^⊥]`. -/
theorem char_subspace {n : Nat} (H : Vec n → Bool) (hH : IsSubspace H) (y : Vec n) :
    sumVecs (fun a => if H a then sign (dot a y) else 0) = card H * perpInd H y := by
  unfold perpInd
  by_cases hp : ∀ a, H a = true → dot a y = false
  · rw [if_pos hp, Int.mul_one]; unfold card; apply sumVecs_congr; intro a
    cases ha : H a
    · rfl
    · simp only [↓reduceIte]; rw [hp a ha]; rfl
  · rw [if_neg hp, Int.mul_zero]
    have hex : ∃ a0, H a0 = true ∧ dot a0 y = true := by
      apply Classical.byContradiction; intro hn; apply hp; intro a ha
      cases hd : dot a y
      · rfl
      · exact absurd ⟨a, ha, hd⟩ hn
    obtain ⟨a0, ha0, hd0⟩ := hex
    have hshift : sumVecs (fun a => if H (xorVec a a0) then sign (dot (xorVec a a0) y) else 0) =
        sumVecs (fun a => if H a then sign (dot a y) else 0) :=
      sumVecs_xor_shift a0 (fun a => if H a then sign (dot a y) else 0)
    have hpt : ∀ a, (if H (xorVec a a0) then sign (dot (xorVec a a0) y) else 0) =
        -(if H a then sign (dot a y) else 0) := by
      intro a
      have hiff : H (xorVec a a0) = H a := by
        cases ha : H a
        · cases hb : H (xorVec a a0)
          · rfl
          · have := hH.2 _ _ hb ha0
            rw [xorVec_assoc, xorVec_self, xorVec_zero_right, ha] at this
            exact absurd this (by decide)
        · exact hH.2 _ _ ha ha0
      rw [hiff]
      cases H a
      · rfl
      · simp only [↓reduceIte]
        rw [dot_xor_left, hd0, sign_xor]
        show sign (dot a y) * (-1) = -sign (dot a y)
        rw [Int.mul_neg, Int.mul_one]
    rw [sumVecs_congr hpt, sumVecs_neg] at hshift
    omega

/-- `|H| · |H^⊥| = N`. -/
theorem card_mul_perp {n : Nat} (H : Vec n → Bool) (hH : IsSubspace H) :
    card H * sumVecs (fun x => perpInd H x) = (2 : Int) ^ n := by
  have h1 : sumVecs (fun y => sumVecs (fun a => if H a then sign (dot a y) else 0)) =
      (2 : Int) ^ n := by
    rw [sumVecs_swap]
    have : ∀ a, sumVecs (fun y => if H a then sign (dot a y) else 0) =
        if isZeroVec a then (2 : Int) ^ n else 0 := by
      intro a
      have hs : sumVecs (fun y => sign (dot a y)) = if isZeroVec a then (2 : Int) ^ n else 0 := by
        rw [← sum_sign_dot_left]; apply sumVecs_congr; intro y; rw [dot_comm]
      cases ha : H a
      · simp only [Bool.false_eq_true, ↓reduceIte, sumVecs_const, Int.mul_zero]
        cases hz : isZeroVec a
        · rfl
        · rw [(isZeroVec_true_iff a).mp hz, hH.1] at ha; exact absurd ha (by decide)
      · simp only [↓reduceIte]; exact hs
    rw [sumVecs_congr this, sumVecs_delta_zero]
  rw [sumVecs_congr (fun y => char_subspace H hH y), sumVecs_mul_left] at h1
  exact h1

/-- **Lemma 1.4 (affine flat transport).** For a subspace `H`, a base frequency `a0` and a
    character `χ(h) = (-1)^{h·x0}` of `H`:
      `∑_{h ∈ H} W_g(a0 + h) χ(h) = |H| ∑_{x ∈ x0 + H^⊥} g(x) (-1)^{a0·x}`. -/
theorem affine_flat_transport {n : Nat} (g : Vec n → Int) (H : Vec n → Bool)
    (hH : IsSubspace H) (a0 x0 : Vec n) :
    sumVecs (fun a => if H a then walsh g (xorVec a0 a) * sign (dot a x0) else 0) =
      card H * sumVecs (fun x => perpInd H (xorVec x x0) * (g x * sign (dot a0 x))) := by
  unfold walsh
  have h1 : ∀ a, (if H a then sumVecs (fun x => g x * sign (dot (xorVec a0 a) x)) *
      sign (dot a x0) else 0) =
      sumVecs (fun x => g x * sign (dot a0 x) * (if H a then sign (dot a (xorVec x x0)) else 0)) := by
    intro a
    cases H a
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, sumVecs_const]
    · simp only [↓reduceIte]; rw [← sumVecs_mul_right]; apply sumVecs_congr; intro x
      rw [dot_xor_left, sign_xor, dot_xor_right, sign_xor]; int_ring
  rw [sumVecs_congr h1, sumVecs_swap, ← sumVecs_mul_left]
  apply sumVecs_congr; intro x
  rw [sumVecs_mul_left, char_subspace H hH]; int_ring

theorem sumVecs_parity {n : Nat} {f g : Vec n → Int} (h : ∀ x, f x % 2 = g x % 2) :
    (sumVecs f - sumVecs g) % 2 = 0 := by
  rw [← sumVecs_sub]
  have : ∀ x, f x - g x = 2 * ((f x - g x) / 2) := fun x => by have := h x; omega
  rw [sumVecs_congr this, sumVecs_mul_left]; omega

theorem perp_card_eq {n d : Nat} (hdn : d ≤ n) (H : Vec n → Bool) (hH : IsSubspace H)
    (hcard : card H = (2 : Int) ^ d) (x0 : Vec n) :
    sumVecs (fun x => perpInd H (xorVec x x0)) = (2 : Int) ^ (n - d) := by
  have hs : sumVecs (fun x => perpInd H (xorVec x x0)) = sumVecs (fun x => perpInd H x) :=
    sumVecs_xor_shift x0 _
  have hc := card_mul_perp H hH
  rw [hcard] at hc
  have e : (2 : Int) ^ n = (2 : Int) ^ d * (2 : Int) ^ (n - d) := by
    rw [← int_pow_add]; congr 1; omega
  rw [e] at hc
  rw [hs]; exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos d)) hc

/-- Lemma 1.4, arithmetic part: for odd-integer-valued `g` and `|H| = 2^d`, `d < n`, the
    transported sum is divisible by `2^(d+1)` (the fiber has an even number of odd terms). -/
theorem affine_flat_transport_dvd {n d : Nat} (hd : d < n) (g : Vec n → Int)
    (hodd : ∀ x, g x % 2 = 1) (H : Vec n → Bool) (hH : IsSubspace H)
    (hcard : card H = (2 : Int) ^ d) (a0 x0 : Vec n) :
    (2 : Int) ^ (d + 1) ∣
      sumVecs (fun a => if H a then walsh g (xorVec a0 a) * sign (dot a x0) else 0) := by
  rw [affine_flat_transport g H hH a0 x0, hcard]
  have hpar := sumVecs_parity (f := fun x => perpInd H (xorVec x x0) * (g x * sign (dot a0 x)))
    (g := fun x => perpInd H (xorVec x x0)) (fun x => by
      show perpInd H (xorVec x x0) * (g x * sign (dot a0 x)) % 2 = perpInd H (xorVec x x0) % 2
      rcases perpInd_cases H (xorVec x x0) with h | h <;> rw [h]
      · simp
      · rw [Int.one_mul]
        have := hodd x
        cases dot a0 x
        · show (g x * 1) % 2 = 1 % 2; rw [Int.mul_one]; omega
        · show (g x * (-1)) % 2 = 1 % 2; rw [Int.mul_neg, Int.mul_one]; omega)
  rw [perp_card_eq (by omega) H hH hcard x0] at hpar
  have hev : (2 : Int) ^ (n - d) % 2 = 0 := by
    have : n - d = (n - d - 1) + 1 := by omega
    rw [this, Int.pow_succ]; exact Int.mul_emod_left _ _
  generalize sumVecs (fun x => perpInd H (xorVec x x0) * (g x * sign (dot a0 x))) = S at hpar ⊢
  have h2 : (2 : Int) ∣ S := Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨c, hc⟩ := h2
  exact ⟨c, by rw [hc, Int.pow_succ]; int_ring⟩

/-- Specialization of Lemma 1.4 to `a0 = 0`, `g = (-1)^F`, in the form used for Theorem 4.1. -/
theorem transport_bool {n : Nat} (F : Vec n → Bool) (H : Vec n → Bool)
    (hH : IsSubspace H) (x0 : Vec n) :
    sumVecs (fun a => if H a then walshBool F a * sign (dot a x0) else 0) =
      card H * (sumVecs (fun x => perpInd H (xorVec x x0)) -
        2 * sumVecs (fun x => perpInd H (xorVec x x0) * (if F x then 1 else 0))) := by
  have T := affine_flat_transport (fun x => sign (F x)) H hH zeroVec x0
  have e1 : ∀ a, (if H a then walsh (fun x => sign (F x)) (xorVec zeroVec a) * sign (dot a x0)
      else 0) = (if H a then walshBool F a * sign (dot a x0) else 0) := by
    intro a; rw [xorVec_zero_left]; rfl
  have e2 : ∀ x, perpInd H (xorVec x x0) * (sign (F x) * sign (dot zeroVec x)) =
      perpInd H (xorVec x x0) - 2 * (perpInd H (xorVec x x0) * (if F x then 1 else 0)) := by
    intro x; rw [dot_zero_left]
    cases F x
    · show _ * (1 * 1) = _ - 2 * (_ * 0); int_ring
    · show _ * ((-1) * 1) = _ - 2 * (_ * 1); int_ring
  rw [sumVecs_congr e1, sumVecs_congr e2, sumVecs_sub, sumVecs_mul_left] at T
  exact T

/-- **Theorem 4.1 (complementary coefficient rigidity), parity identity.** Let `F` be Boolean
    with `W_F ≡ s (mod 2s)`, `s = 2^k`, `k ≥ 2`, `n - k ≥ 2`, and let `P0(a) = ⌊W_F(a)/(2s)⌋`
    be the phase. For every `k`-dimensional direction space `H` and every coset `L = x0 + H^⊥`,
      `∑_{x ∈ L} F(x) ≡ ∑_{a ∈ H} P0(a)  (mod 2)`.
    (The normalized phase `P = P0 + u` has the same sum over `H`, since `|H|` is even.) -/
theorem complementary_parity {n k : Nat} (hk2 : 2 ≤ k) (hnk : k + 2 ≤ n) (F : Vec n → Bool)
    (hres : ∀ a, walshBool F a % (2 * (2 : Int) ^ k) = (2 : Int) ^ k)
    (H : Vec n → Bool) (hH : IsSubspace H) (hcard : card H = (2 : Int) ^ k) (x0 : Vec n) :
    (sumVecs (fun x => perpInd H (xorVec x x0) * (if F x then 1 else 0)) +
      sumVecs (fun a => if H a then walshBool F a / (2 * (2 : Int) ^ k) else 0)) % 2 = 0 := by
  have hs : 0 < (2 : Int) ^ k := two_pow_pos k
  have T := transport_bool F H hH x0
  rw [hcard, perp_card_eq (by omega) H hH hcard x0] at T
  -- decompose the left side: W = 2 s q + s
  have hdec : ∀ a, (if H a then walshBool F a * sign (dot a x0) else 0) =
      (2 : Int) ^ k * (2 * (if H a then walshBool F a / (2 * (2 : Int) ^ k) * sign (dot a x0) else 0)
        + (if H a then sign (dot a x0) else 0)) := by
    intro a
    cases H a
    · simp
    · simp only [↓reduceIte]
      have ed := Int.emod_add_ediv (walshBool F a) (2 * (2 : Int) ^ k)
      rw [hres a] at ed
      conv => lhs; rw [← ed]
      int_ring
  rw [sumVecs_congr hdec, sumVecs_mul_left, sumVecs_add, sumVecs_mul_left,
    char_subspace H hH x0, hcard] at T
  have T' := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hs) T
  have hpar := sumVecs_parity
    (f := fun a => if H a then walshBool F a / (2 * (2 : Int) ^ k) * sign (dot a x0) else 0)
    (g := fun a => if H a then walshBool F a / (2 * (2 : Int) ^ k) else 0) (fun a => by
      show (if H a then _ else 0) % 2 = (if H a then _ else 0) % 2
      cases H a
      · simp
      · simp only [↓reduceIte]
        cases dot a x0
        · show (_ * 1) % 2 = _; rw [Int.mul_one]
        · show (_ * (-1)) % 2 = _; rw [Int.mul_neg, Int.mul_one]; omega)
  obtain ⟨u, hu⟩ := two_pow_dvd_of_le (a := 2) (b := k) hk2
  obtain ⟨v, hv⟩ := two_pow_dvd_of_le (a := 2) (b := n - k) (by omega)
  rw [show (2 : Int) ^ 2 = 4 from rfl] at hu hv
  rcases perpInd_cases H x0 with hp | hp <;> rw [hp] at T' <;> omega

/-- **Theorem 4.1, lower-dimensional fibers.** Under the same residue hypothesis, every coset of
    `H^⊥` for a subspace `H` of dimension `d ≤ k - 1` (with `n - d ≥ 2`) has even `F`-weight. With
    coordinate subspaces this says all ANF coefficients of `F` above degree `n - k` vanish. -/
theorem complementary_even_fiber {n k d : Nat} (hk2 : 2 ≤ k) (hdk : d + 1 ≤ k) (hnd : d + 2 ≤ n)
    (F : Vec n → Bool) (hres : ∀ a, walshBool F a % (2 * (2 : Int) ^ k) = (2 : Int) ^ k)
    (H : Vec n → Bool) (hH : IsSubspace H) (hcard : card H = (2 : Int) ^ d) (x0 : Vec n) :
    sumVecs (fun x => perpInd H (xorVec x x0) * (if F x then 1 else 0)) % 2 = 0 := by
  have T := transport_bool F H hH x0
  rw [hcard, perp_card_eq (by omega) H hH hcard x0] at T
  -- the left side is `s` times a sum of `2^d` odd terms
  have hdec : ∀ a, (if H a then walshBool F a * sign (dot a x0) else 0) =
      (2 : Int) ^ k * (if H a then (2 * (walshBool F a / (2 * (2 : Int) ^ k)) + 1) * sign (dot a x0)
        else 0) := by
    intro a
    cases H a
    · simp
    · simp only [↓reduceIte]
      have ed := Int.emod_add_ediv (walshBool F a) (2 * (2 : Int) ^ k)
      rw [hres a] at ed
      conv => lhs; rw [← ed]
      int_ring
  rw [sumVecs_congr hdec, sumVecs_mul_left] at T
  have hpar := sumVecs_parity
    (f := fun a => if H a then (2 * (walshBool F a / (2 * (2 : Int) ^ k)) + 1) * sign (dot a x0)
      else 0)
    (g := fun a => if H a then (1 : Int) else 0) (fun a => by
      show (if H a then _ else 0) % 2 = (if H a then _ else 0) % 2
      cases H a
      · simp
      · simp only [↓reduceIte]
        cases dot a x0
        · show (_ * 1) % 2 = _; rw [Int.mul_one]; omega
        · show (_ * (-1)) % 2 = _; rw [Int.mul_neg, Int.mul_one]; omega)
  change (_ - card H) % 2 = 0 at hpar
  rw [hcard] at hpar
  generalize sumVecs (fun a => if H a then (2 * (walshBool F a / (2 * (2 : Int) ^ k)) + 1) *
    sign (dot a x0) else 0) = Tsum at T hpar
  generalize sumVecs (fun x => perpInd H (xorVec x x0) * (if F x then 1 else 0)) = Φ at T ⊢
  -- `2^(d+2) ∣ 2^k · Tsum`
  have hL : (2 : Int) ^ d * 4 ∣ (2 : Int) ^ k * Tsum := by
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨u, hu⟩ := two_pow_dvd_of_le (a := 2) (b := k) hk2
      rw [show (2 : Int) ^ 2 = 4 from rfl] at hu
      exact ⟨u * Tsum, by rw [hu]; show _ = (1 : Int) * 4 * (u * Tsum); int_ring⟩
    · have hev : (2 : Int) ^ d % 2 = 0 := by
        have : d = (d - 1) + 1 := by omega
        rw [this, Int.pow_succ]; exact Int.mul_emod_left _ _
      obtain ⟨t, ht⟩ : (2 : Int) ∣ Tsum := Int.dvd_of_emod_eq_zero (by omega)
      have e : (2 : Int) ^ k = (2 : Int) ^ d * 2 * (2 : Int) ^ (k - d - 1) := by
        rw [← Int.pow_succ, ← int_pow_add]; congr 1; omega
      exact ⟨(2 : Int) ^ (k - d - 1) * t, by
        rw [e, ht, show (4 : Int) = 2 * 2 from rfl]; int_ring⟩
  rw [T] at hL
  obtain ⟨c, hc⟩ := hL
  rw [Int.mul_assoc] at hc
  have h4 := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos d)) hc
  obtain ⟨v, hv⟩ := two_pow_dvd_of_le (a := 2) (b := n - d) (by omega)
  rw [show (2 : Int) ^ 2 = 4 from rfl] at hv
  omega

/-! ### 9.7 Coordinate form of Theorem 4.1: ANF degree and complementary coefficients -/

/-- `subB a I`: the support of `a` lies inside the support of `I`. -/
def subB : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => true
  | _ + 1, a, I => (!(a ⟨0, Nat.zero_lt_succ _⟩) || I ⟨0, Nat.zero_lt_succ _⟩) &&
      subB (tailVec a) (tailVec I)

/-- Hamming weight of a vector. -/
def wt : {n : Nat} → Vec n → Nat
  | 0, _ => 0
  | _ + 1, a => (if a ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + wt (tailVec a)

/-- Coordinate complement. -/
def complVec {n : Nat} (I : Vec n) : Vec n := fun i => !(I i)

/-- ANF coefficient of `F` at the monomial `x^J` (Möbius sum over `x ⊆ J`), read mod 2. -/
def anfCoeff {n : Nat} (F : Vec n → Bool) (J : Vec n) : Int :=
  sumVecs (fun x => if subB x J then (if F x then 1 else 0) else 0)

/-- ANF coefficient (mod 2) of an integer-valued phase at `a^I`. -/
def anfCoeffInt {n : Nat} (P : Vec n → Int) (I : Vec n) : Int :=
  sumVecs (fun a => if subB a I then P a else 0)

theorem subB_iff : {n : Nat} → (a I : Vec n) →
    (subB a I = true ↔ ∀ i, a i = true → I i = true)
  | 0, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | m + 1, a, I => by
    have ih := subB_iff (tailVec a) (tailVec I)
    show ((!(a ⟨0, Nat.zero_lt_succ m⟩) || I ⟨0, Nat.zero_lt_succ m⟩) &&
      subB (tailVec a) (tailVec I)) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, ht⟩ ⟨k, hk⟩ hak
      cases k with
      | zero =>
        have ha0 : a ⟨0, Nat.zero_lt_succ m⟩ = true := hak
        rw [ha0] at h0
        have : I ⟨0, Nat.zero_lt_succ m⟩ = true := by simpa using h0
        exact this
      | succ k => exact ht ⟨k, by omega⟩ hak
    · intro h
      refine ⟨?_, fun ⟨k, hk⟩ hak => h ⟨k + 1, by omega⟩ hak⟩
      cases h0 : a ⟨0, Nat.zero_lt_succ m⟩
      · simp
      · rw [h ⟨0, Nat.zero_lt_succ m⟩ h0]; simp

theorem coord_subspace {n : Nat} (I : Vec n) : IsSubspace (fun a => subB a I) := by
  constructor
  · show subB zeroVec I = true
    rw [subB_iff]; intro i h; simp [zeroVec] at h
  · intro a b ha hb
    have ha' := (subB_iff a I).mp ha
    have hb' := (subB_iff b I).mp hb
    show subB (xorVec a b) I = true
    rw [subB_iff]; intro i h
    simp only [xorVec] at h
    cases hai : a i
    · rw [hai] at h; exact hb' i (by simpa using h)
    · exact ha' i hai

theorem card_coord : {n : Nat} → (I : Vec n) → card (fun a => subB a I) = (2 : Int) ^ wt I
  | 0, _ => rfl
  | m + 1, I => by
    have ih := card_coord (tailVec I)
    unfold card at ih ⊢
    show sumVecs (fun v => if subB (consVec false v) I then (1 : Int) else 0) +
      sumVecs (fun v => if subB (consVec true v) I then (1 : Int) else 0) =
      (2 : Int) ^ ((if I ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + wt (tailVec I))
    have hf : ∀ v : Vec m, subB (consVec false v) I = subB v (tailVec I) := fun v => by
      show ((!false || I ⟨0, Nat.zero_lt_succ m⟩) &&
        subB (tailVec (consVec false v)) (tailVec I)) = _
      rw [tailVec_cons]; simp
    have ht : ∀ v : Vec m, subB (consVec true v) I =
        (I ⟨0, Nat.zero_lt_succ m⟩ && subB v (tailVec I)) := fun v => by
      show ((!true || I ⟨0, Nat.zero_lt_succ m⟩) &&
        subB (tailVec (consVec true v)) (tailVec I)) = _
      rw [tailVec_cons]; simp
    have e1 : sumVecs (fun v => if subB (consVec false v) I then (1 : Int) else 0) =
        sumVecs (fun v => if subB v (tailVec I) then (1 : Int) else 0) :=
      sumVecs_congr (fun v => by rw [hf v])
    rw [e1, ih]
    cases h0 : I ⟨0, Nat.zero_lt_succ m⟩
    · have e2 : sumVecs (fun v => if subB (consVec true v) I then (1 : Int) else 0) = 0 := by
        have : ∀ v : Vec m, (if subB (consVec true v) I then (1 : Int) else 0) = 0 := by
          intro v; rw [ht v, h0]; rfl
        rw [sumVecs_congr this, sumVecs_const, Int.mul_zero]
      rw [e2]; simp
    · have e2 : sumVecs (fun v => if subB (consVec true v) I then (1 : Int) else 0) =
          sumVecs (fun v => if subB v (tailVec I) then (1 : Int) else 0) :=
        sumVecs_congr (fun v => by rw [ht v, h0, Bool.true_and])
      rw [e2, ih]
      simp only [↓reduceIte]
      rw [Nat.add_comm, Int.pow_succ]; int_ring

theorem dot_disjoint : {n : Nat} → (a x : Vec n) →
    (∀ i, a i = true → x i = false) → dot a x = false
  | 0, _, _, _ => rfl
  | m + 1, a, x, h => by
    unfold dot
    rw [dot_disjoint (tailVec a) (tailVec x) (fun ⟨k, hk⟩ hak => h ⟨k + 1, by omega⟩ hak)]
    cases ha : a ⟨0, Nat.zero_lt_succ m⟩
    · rfl
    · rw [h _ ha]; rfl

theorem perpInd_coord {n : Nat} (I x : Vec n) :
    perpInd (fun a => subB a I) x = if subB x (complVec I) then 1 else 0 := by
  unfold perpInd
  by_cases hp : ∀ a, (fun a => subB a I) a = true → dot a x = false
  · rw [if_pos hp]
    have : subB x (complVec I) = true := by
      rw [subB_iff]; intro i hxi
      show (!(I i)) = true
      cases hI : I i
      · rfl
      · exfalso
        have hb : subB (basisVec i) I = true := by
          rw [subB_iff]; intro j hj
          have : j = i := of_decide_eq_true hj
          rw [this]; exact hI
        have := hp _ hb
        rw [dot_comm, dot_basisVec] at this
        rw [this] at hxi; exact absurd hxi (by decide)
    rw [this]; simp
  · rw [if_neg hp]
    have : subB x (complVec I) = false := by
      cases h : subB x (complVec I)
      · rfl
      · exfalso; apply hp; intro a ha
        apply dot_disjoint; intro i hai
        have h1 := (subB_iff a I).mp ha i hai
        cases hx : x i
        · rfl
        · have := (subB_iff x (complVec I)).mp h i hx
          simp [complVec, h1] at this
    rw [this]; simp

theorem wt_compl : {n : Nat} → (I : Vec n) → wt (complVec I) + wt I = n
  | 0, _ => rfl
  | m + 1, I => by
    have ih := wt_compl (tailVec I)
    show ((if !(I ⟨0, Nat.zero_lt_succ m⟩) then 1 else 0) + wt (complVec (tailVec I))) +
      ((if I ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + wt (tailVec I)) = m + 1
    cases I ⟨0, Nat.zero_lt_succ m⟩ <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem complVec_compl {n : Nat} (I : Vec n) : complVec (complVec I) = I := by
  funext i; simp [complVec]

/-- **Theorem 4.1, coefficient form: `f_{I^c} = p_I` for `|I| = k`.** -/
theorem complementary_coefficients {n k : Nat} (hk2 : 2 ≤ k) (hnk : k + 2 ≤ n)
    (F : Vec n → Bool) (hres : ∀ a, walshBool F a % (2 * (2 : Int) ^ k) = (2 : Int) ^ k)
    (I : Vec n) (hI : wt I = k) :
    (anfCoeff F (complVec I) +
      anfCoeffInt (fun a => walshBool F a / (2 * (2 : Int) ^ k)) I) % 2 = 0 := by
  have := complementary_parity hk2 hnk F hres (fun a => subB a I) (coord_subspace I)
    (by rw [card_coord, hI]) zeroVec
  have e1 : ∀ x, perpInd (fun a => subB a I) (xorVec x zeroVec) * (if F x then 1 else 0) =
      if subB x (complVec I) then (if F x then 1 else 0) else 0 := by
    intro x; rw [xorVec_zero_right, perpInd_coord]; cases subB x (complVec I) <;> simp
  rw [sumVecs_congr e1] at this; exact this

/-- **Theorem 4.1, degree form: `deg f ≤ n - k`.** Every ANF coefficient `f_J` with
    `|J| > n - k` vanishes. -/
theorem anf_degree_le {n k : Nat} (hk2 : 2 ≤ k) (hnk : k + 2 ≤ n)
    (F : Vec n → Bool) (hres : ∀ a, walshBool F a % (2 * (2 : Int) ^ k) = (2 : Int) ^ k)
    (J : Vec n) (hJ : n - k < wt J) :
    anfCoeff F J % 2 = 0 := by
  have hw := wt_compl J
  have := complementary_even_fiber (d := wt (complVec J)) hk2 (by omega) (by omega) F hres
    (fun a => subB a (complVec J)) (coord_subspace _) (card_coord _) zeroVec
  have e1 : ∀ x, perpInd (fun a => subB a (complVec J)) (xorVec x zeroVec) *
      (if F x then 1 else 0) = if subB x J then (if F x then 1 else 0) else 0 := by
    intro x; rw [xorVec_zero_right, perpInd_coord, complVec_compl]; cases subB x J <;> simp
  rw [sumVecs_congr e1] at this; exact this

/-! ### 9.8 Collision laws (Chapter 6) -/

/-- Ordered collision count `C(G) = #{(x, x') : G x = G x'} = ∑_y m_y²`. -/
def collisions {d r : Nat} (G : Vec d → Vec r) : Int :=
  sumVecs (fun x => sumVecs (fun x' => if isZeroVec (xorVec (G x) (G x')) then 1 else 0))

/-- Histogram transform `W_m(b) = ∑_x (-1)^{b · G(x)}`. -/
def histW {d r : Nat} (G : Vec d → Vec r) (b : Vec r) : Int :=
  sumVecs (fun x => sign (dot b (G x)))

theorem double_sum_mul {n : Nat} (f g : Vec n → Int) :
    sumVecs (fun x => sumVecs (fun x' => f x * g x')) = sumVecs f * sumVecs g := by
  rw [← sumVecs_mul_right]; apply sumVecs_congr; intro x; rw [sumVecs_mul_left]

/-- **Collision law.** `2^r C(G) = ∑_b W_m(b)²`, i.e. `C(G) - 2^(2d-r) = 2^(-r) ∑_{b≠0} W_m(b)²`. -/
theorem collision_law {d r : Nat} (G : Vec d → Vec r) :
    sumVecs (fun b => histW G b * histW G b) = (2 : Int) ^ r * collisions G := by
  unfold histW collisions
  have h1 : ∀ b, sumVecs (fun x => sign (dot b (G x))) * sumVecs (fun x => sign (dot b (G x))) =
      sumVecs (fun x => sumVecs (fun x' => sign (dot b (xorVec (G x) (G x'))))) := by
    intro b; rw [← double_sum_mul]; apply sumVecs_congr; intro x; apply sumVecs_congr; intro x'
    rw [dot_xor_right, sign_xor]
  rw [sumVecs_congr h1, sumVecs_swap, ← sumVecs_mul_left]
  apply sumVecs_congr; intro x
  rw [sumVecs_swap, ← sumVecs_mul_left]
  apply sumVecs_congr; intro x'
  rw [sum_sign_dot_left]; split <;> simp

/-- Integer autocorrelation `N R_P(h) = ∑_a (-1)^{P(a) + P(a+h)}`. -/
def autoc {n : Nat} (P : Vec n → Bool) (h : Vec n) : Int :=
  sumVecs (fun a => sign (P a) * sign (P (xorVec a h)))

/-- Boolean derivative `Δ_h P(x) = P(x) + P(x + h)`. -/
def bderiv {n : Nat} (P : Vec n → Bool) (h : Vec n) (x : Vec n) : Bool :=
  xor (P x) (P (xorVec x h))

/-- Ordered collision count of the pair map `x ↦ (u x, v x) ∈ F_2^2`. -/
def collisions2 {n : Nat} (u v : Vec n → Bool) : Int :=
  sumVecs (fun x => sumVecs (fun x' => if (u x == u x') && (v x == v x') then 1 else 0))

theorem double_sum_quad {n : Nat} (f1 g1 f2 g2 f3 g3 : Vec n → Int) :
    sumVecs (fun x => sumVecs (fun x' => 1 + f1 x * g1 x' + f2 x * g2 x' + f3 x * g3 x')) =
      (2 : Int) ^ n * (2 : Int) ^ n + sumVecs f1 * sumVecs g1 + sumVecs f2 * sumVecs g2 +
        sumVecs f3 * sumVecs g3 := by
  have inner : ∀ x, sumVecs (fun x' => 1 + f1 x * g1 x' + f2 x * g2 x' + f3 x * g3 x') =
      (2 : Int) ^ n + f1 x * sumVecs g1 + f2 x * sumVecs g2 + f3 x * sumVecs g3 := by
    intro x
    rw [sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_const, sumVecs_mul_left, sumVecs_mul_left,
      sumVecs_mul_left, Int.mul_one]
  rw [sumVecs_congr inner, sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_const,
    sumVecs_mul_right, sumVecs_mul_right, sumVecs_mul_right]

/-- Pair collision law: `4 C(u, v) = N² + (∑(-1)^u)² + (∑(-1)^v)² + (∑(-1)^{u+v})²`. -/
theorem collision_pair {n : Nat} (u v : Vec n → Bool) :
    4 * collisions2 u v = (2 : Int) ^ n * (2 : Int) ^ n +
      sumVecs (fun x => sign (u x)) * sumVecs (fun x => sign (u x)) +
      sumVecs (fun x => sign (v x)) * sumVecs (fun x => sign (v x)) +
      sumVecs (fun x => sign (u x) * sign (v x)) * sumVecs (fun x => sign (u x) * sign (v x)) := by
  rw [← double_sum_quad]
  unfold collisions2
  rw [← sumVecs_mul_left]; apply sumVecs_congr; intro x
  rw [← sumVecs_mul_left]; apply sumVecs_congr; intro x'
  cases u x <;> cases u x' <;> cases v x <;> cases v x' <;> decide

theorem sum_sign_bderiv {n : Nat} (P : Vec n → Bool) (h : Vec n) :
    sumVecs (fun x => sign (bderiv P h x)) = autoc P h := by
  unfold autoc bderiv; apply sumVecs_congr; intro x; rw [sign_xor]

theorem xor_swap {n : Nat} (x h j : Vec n) :
    xorVec (xorVec x j) h = xorVec (xorVec x h) j := by
  funext i; simp only [xorVec]; cases x i <;> cases h i <;> cases j i <;> rfl

theorem sum_sign_bderiv2 {n : Nat} (P : Vec n → Bool) (h j : Vec n) :
    sumVecs (fun x => sign (bderiv P h x) * sign (bderiv P j x)) = autoc P (xorVec h j) := by
  have e : ∀ x, sign (bderiv P h x) * sign (bderiv P j x) =
      sign (P (xorVec x h)) * sign (P (xorVec x j)) := by
    intro x; unfold bderiv; rw [sign_xor, sign_xor]
    have := sign_sq (P x)
    calc sign (P x) * sign (P (xorVec x h)) * (sign (P x) * sign (P (xorVec x j)))
        = (sign (P x) * sign (P x)) * (sign (P (xorVec x h)) * sign (P (xorVec x j))) := by
          int_ring
      _ = _ := by rw [this, Int.one_mul]
  rw [sumVecs_congr e]
  have hs := sumVecs_xor_shift h (fun x => sign (P (xorVec x h)) * sign (P (xorVec x j)))
  rw [← hs]; unfold autoc; apply sumVecs_congr; intro x
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right, xorVec_assoc]

/-- **Theorem 6.1 (two-direction collision identity).** For `G = (Δ_h P, Δ_j P)`,
    `4 C(G) = N² + (N R_P(h))² + (N R_P(j))² + (N R_P(h+j))²`, i.e.
    `C(G) - N²/4 = (N²/4)(R_P(h)² + R_P(j)² + R_P(h+j)²)`. -/
theorem two_direction_collision {n : Nat} (P : Vec n → Bool) (h j : Vec n) :
    4 * collisions2 (bderiv P h) (bderiv P j) = (2 : Int) ^ n * (2 : Int) ^ n +
      autoc P h * autoc P h + autoc P j * autoc P j +
      autoc P (xorVec h j) * autoc P (xorVec h j) := by
  rw [collision_pair, sum_sign_bderiv, sum_sign_bderiv, sum_sign_bderiv2]

/-- Plane-label count: `Z_y = #{x : Δ_hΔ_j P(x) = 0, G(x) = y}` (each zero plane counted 4×,
    so `Z_y = 4 a_y`). -/
def planeCount {n : Nat} (P : Vec n → Bool) (h j : Vec n) (y1 y2 : Bool) : Int :=
  sumVecs (fun x => if !(bderiv (bderiv P h) j x) && (bderiv P h x == y1) &&
    (bderiv P j x == y2) then 1 else 0)

/-- Zero-plane mass: `A4 = #{x : Δ_hΔ_j P(x) = 0} = 4A`. -/
def zeroMass {n : Nat} (P : Vec n → Bool) (h j : Vec n) : Int :=
  sumVecs (fun x => if bderiv (bderiv P h) j x then 0 else 1)

def activeCount {n : Nat} (P : Vec n → Bool) (h j : Vec n) (y1 y2 : Bool) : Int :=
  sumVecs (fun x => if bderiv (bderiv P h) j x && (bderiv P h x == y1) &&
    (bderiv P j x == y2) then 1 else 0)

theorem active_flip2 {n : Nat} (P : Vec n → Bool) (h j : Vec n) (y1 y2 : Bool) :
    activeCount P h j y1 y2 = activeCount P h j y1 (!y2) := by
  unfold activeCount
  have hs := sumVecs_xor_shift h (fun x => if bderiv (bderiv P h) j x && (bderiv P h x == y1) &&
    (bderiv P j x == y2) then (1 : Int) else 0)
  rw [← hs]; apply sumVecs_congr; intro x
  simp only [bderiv]
  have v1 : xorVec (xorVec x h) h = x := by rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
  have v2 : xorVec (xorVec (xorVec x h) j) h = xorVec x j := by rw [xor_swap, v1]
  have v3 : xorVec (xorVec x j) h = xorVec (xorVec x h) j := xor_swap x h j
  simp only [v1, v2, v3]
  cases P x <;> cases P (xorVec x h) <;> cases P (xorVec x j) <;>
    cases P (xorVec (xorVec x h) j) <;> cases y1 <;> cases y2 <;> rfl

theorem active_flip1 {n : Nat} (P : Vec n → Bool) (h j : Vec n) (y1 y2 : Bool) :
    activeCount P h j y1 y2 = activeCount P h j (!y1) y2 := by
  unfold activeCount
  have hs := sumVecs_xor_shift j (fun x => if bderiv (bderiv P h) j x && (bderiv P h x == y1) &&
    (bderiv P j x == y2) then (1 : Int) else 0)
  rw [← hs]; apply sumVecs_congr; intro x
  simp only [bderiv]
  have w1 : xorVec (xorVec x j) j = x := by rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
  have w2 : xorVec (xorVec x j) h = xorVec (xorVec x h) j := xor_swap x h j
  simp only [w1, w2]
  cases P x <;> cases P (xorVec x h) <;> cases P (xorVec x j) <;>
    cases P (xorVec (xorVec x h) j) <;> cases y1 <;> cases y2 <;> rfl

/-- **Theorem 6.2 (exact plane decomposition), integer form.** With `Z_y = 4 a_y`, `A4 = 4A`:
    `4 Z_y = A4 + (-1)^{y1} N R_P(h) + (-1)^{y2} N R_P(j) + (-1)^{y1+y2} N R_P(h+j)`,
    i.e. `a_y = (N/16)(θ + (-1)^{y1} R_P(h) + (-1)^{y2} R_P(j) + (-1)^{y1+y2} R_P(h+j))`. -/
theorem plane_decomposition {n : Nat} (P : Vec n → Bool) (h j : Vec n) (y1 y2 : Bool) :
    4 * planeCount P h j y1 y2 = zeroMass P h j + sign y1 * autoc P h + sign y2 * autoc P j +
      sign y1 * sign y2 * autoc P (xorVec h j) := by
  -- the four active counts are equal and sum to `N - A4`
  have f1 := active_flip1 P h j
  have f2 := active_flip2 P h j
  have hsum : activeCount P h j false false + activeCount P h j false true +
      activeCount P h j true false + activeCount P h j true true =
      (2 : Int) ^ n - zeroMass P h j := by
    unfold activeCount zeroMass
    rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add,
      show (2 : Int) ^ n = sumVecs (fun _ : Vec n => (1 : Int)) by rw [sumVecs_const, Int.mul_one],
      ← sumVecs_sub]
    apply sumVecs_congr; intro x
    cases bderiv (bderiv P h) j x <;> cases bderiv P h x <;> cases bderiv P j x <;> rfl
  -- full label counts by Fourier expansion
  have hm : sumVecs (fun x => 4 * (if (bderiv P h x == y1) && (bderiv P j x == y2) then 1 else 0)) =
      (2 : Int) ^ n + sign y1 * autoc P h + sign y2 * autoc P j +
        sign y1 * sign y2 * autoc P (xorVec h j) := by
    rw [← sum_sign_bderiv, ← sum_sign_bderiv, ← sum_sign_bderiv2, ← sumVecs_mul_left,
      ← sumVecs_mul_left, ← sumVecs_mul_left]
    have : ∀ x, 4 * (if (bderiv P h x == y1) && (bderiv P j x == y2) then (1 : Int) else 0) =
        1 + sign y1 * sign (bderiv P h x) + sign y2 * sign (bderiv P j x) +
          sign y1 * sign y2 * (sign (bderiv P h x) * sign (bderiv P j x)) := by
      intro x; cases bderiv P h x <;> cases bderiv P j x <;> cases y1 <;> cases y2 <;> decide
    rw [sumVecs_congr this, sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_const, Int.mul_one]
  have hsplit : sumVecs (fun x => 4 * (if (bderiv P h x == y1) && (bderiv P j x == y2) then 1 else 0)) =
      4 * planeCount P h j y1 y2 + 4 * activeCount P h j y1 y2 := by
    unfold planeCount activeCount
    rw [← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_add]; apply sumVecs_congr; intro x
    cases bderiv (bderiv P h) j x <;> cases bderiv P h x <;> cases bderiv P j x <;>
      cases y1 <;> cases y2 <;> rfl
  have hall : 4 * activeCount P h j y1 y2 = (2 : Int) ^ n - zeroMass P h j := by
    have a1 := f1 false false; have a2 := f2 false false; have a3 := f2 true false
    simp only [Bool.not_false] at a1 a2 a3
    cases y1 <;> cases y2 <;> omega
  omega

/-- Collision excess as plane concentration: `16 C(G) - 4 N² = ∑_y (4 Z_y - A4)²`, i.e.
    `C(G) - N²/4 = 16 ∑_y (a_y - A/4)²`. -/
theorem plane_excess {n : Nat} (P : Vec n → Bool) (h j : Vec n) :
    16 * collisions2 (bderiv P h) (bderiv P j) - 4 * ((2 : Int) ^ n * (2 : Int) ^ n) =
      (4 * planeCount P h j false false - zeroMass P h j) *
          (4 * planeCount P h j false false - zeroMass P h j) +
        (4 * planeCount P h j false true - zeroMass P h j) *
          (4 * planeCount P h j false true - zeroMass P h j) +
        (4 * planeCount P h j true false - zeroMass P h j) *
          (4 * planeCount P h j true false - zeroMass P h j) +
        (4 * planeCount P h j true true - zeroMass P h j) *
          (4 * planeCount P h j true true - zeroMass P h j) := by
  have c := two_direction_collision P h j
  have p1 := plane_decomposition P h j false false
  have p2 := plane_decomposition P h j false true
  have p3 := plane_decomposition P h j true false
  have p4 := plane_decomposition P h j true true
  simp only [show sign false = 1 from rfl, show sign true = -1 from rfl, Int.one_mul,
    Int.neg_mul, Int.neg_neg, Int.mul_one] at p1 p2 p3 p4
  have e1 : 4 * planeCount P h j false false - zeroMass P h j =
      autoc P h + autoc P j + autoc P (xorVec h j) := by omega
  have e2 : 4 * planeCount P h j false true - zeroMass P h j =
      autoc P h - autoc P j - autoc P (xorVec h j) := by omega
  have e3 : 4 * planeCount P h j true false - zeroMass P h j =
      -autoc P h + autoc P j - autoc P (xorVec h j) := by omega
  have e4 : 4 * planeCount P h j true true - zeroMass P h j =
      -autoc P h - autoc P j + autoc P (xorVec h j) := by omega
  rw [e1, e2, e3, e4]
  have : 16 * collisions2 (bderiv P h) (bderiv P j) = 4 * (4 * collisions2 (bderiv P h) (bderiv P j)) := by
    omega
  rw [this, c]
  generalize autoc P h = a; generalize autoc P j = b; generalize autoc P (xorVec h j) = c
  int_ring

/-! ### 9.9 The active cubic cube shape (Theorem 6.4, first part) -/

theorem sumVecs_ge_single {n : Nat} (f : Vec n → Int) (hf : ∀ x, 0 ≤ f x) (x0 : Vec n) :
    f x0 ≤ sumVecs f := by
  have h1 : sumVecs (fun x => if isZeroVec (xorVec x x0) then f x else 0) ≤ sumVecs f :=
    sumVecs_mono (fun x => by
      split
      · exact Int.le_refl _
      · exact hf x)
  have h2 : sumVecs (fun x => if isZeroVec (xorVec x x0) then f x else 0) = f x0 := by
    have hs := sumVecs_xor_shift x0 (fun x => if isZeroVec (xorVec x x0) then f x else 0)
    rw [← hs]
    have : ∀ x, (if isZeroVec (xorVec (xorVec x x0) x0) then f (xorVec x x0) else 0) =
        (if isZeroVec x then f (xorVec x x0) else 0) := by
      intro x; rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
    rw [sumVecs_congr this, sumVecs_delta_fun, xorVec_zero_left]
  omega

/-- **Theorem 6.4, local shape.** An active local cubic (an odd-weight Boolean function on three
    bits) has Walsh magnitudes `(6, 2, 2, 2, 2, 2, 2, 2)` up to order: every `|V(j)|` is `2` or
    `6`, and exactly one frequency carries `6`. -/
theorem active_cube_shape (p : Vec 3 → Bool) (hodd : ¬ (2 : Int) ∣ hammingWeight p) :
    (∀ j, walshBool p j * walshBool p j = 4 ∨ walshBool p j * walshBool p j = 36) ∧
    sumVecs (fun j => if walshBool p j * walshBool p j = 36 then (1 : Int) else 0) = 1 := by
  obtain ⟨hq, hsum⟩ := local_energy_quantized (k := 3) (by decide) p hodd
  -- energy units `e_j = (V² - 4)/32 ≥ 0` sum to one
  have he : ∀ j, walshBool p j * walshBool p j - 4 = 32 * ((walshBool p j * walshBool p j - 4) / 32) :=
    fun j => by obtain ⟨c, hc⟩ := (hq j).2; rw [hc, Int.mul_ediv_cancel_left _ (by decide)]
  have hnn : ∀ j, 0 ≤ (walshBool p j * walshBool p j - 4) / 32 := by
    intro j
    have h2 := (hq j).1
    have ed := Int.emod_add_ediv (walshBool p j) 4
    rw [h2] at ed
    generalize walshBool p j / 4 = m at ed
    rw [← ed]
    have e : (2 + 4 * m) * (2 + 4 * m) - 4 = 16 * (m * (m + 1)) := by int_ring
    rw [e]
    have : 0 ≤ m * (m + 1) := by
      rcases (show 0 ≤ m ∨ m ≤ -1 by omega) with h | h
      · exact Int.mul_nonneg h (by omega)
      · have := Int.mul_nonneg (show 0 ≤ -m by omega) (show 0 ≤ -(m + 1) by omega)
        rw [Int.neg_mul_neg] at this; exact this
    have hdiv : (16 * (m * (m + 1))) / 32 = (m * (m + 1)) / 2 := by
      rw [show (32 : Int) = 16 * 2 from rfl, Int.mul_ediv_mul_of_pos _ _ (by decide)]
    rw [hdiv]; exact Int.ediv_nonneg this (by decide)
  have hE : sumVecs (fun j => (walshBool p j * walshBool p j - 4) / 32) = 1 := by
    have : sumVecs (fun j => walshBool p j * walshBool p j - 4) =
        32 * sumVecs (fun j => (walshBool p j * walshBool p j - 4) / 32) := by
      rw [← sumVecs_mul_left]; exact sumVecs_congr he
    rw [hsum] at this
    have h32 : (2 : Int) ^ 3 * (2 : Int) ^ 3 - 4 * (2 : Int) ^ 3 = 32 * 1 := by decide
    rw [h32] at this
    exact (Int.eq_of_mul_eq_mul_left (by decide) this).symm
  have hle : ∀ j, (walshBool p j * walshBool p j - 4) / 32 ≤ 1 := fun j => by
    have := sumVecs_ge_single _ hnn j; omega
  have hval : ∀ j, walshBool p j * walshBool p j = 4 ∨ walshBool p j * walshBool p j = 36 := by
    intro j; have := he j; have := hnn j; have := hle j; omega
  refine ⟨hval, ?_⟩
  have hc : sumVecs (fun j => if walshBool p j * walshBool p j = 36 then (1 : Int) else 0) =
      sumVecs (fun j => (walshBool p j * walshBool p j - 4) / 32) := by
    apply sumVecs_congr; intro j
    rcases hval j with h | h <;> simp only [h] <;> decide
  rw [hc, hE]

/-! ### 9.10 Carry functions and the defect–carry coset (Theorem 10.1) -/

/-- `(-1)^z` for an integer `z`. -/
def parSign (z : Int) : Int := if z % 2 = 0 then 1 else -1

/-- Integer character coefficients of the monomial `x^S`: `c_S(T) = [T ⊆ S] (-1)^{|T|}`. -/
def monoCoeff : {n : Nat} → Vec n → Vec n → Int
  | 0, _, _ => 1
  | _ + 1, S, T =>
    (if T ⟨0, Nat.zero_lt_succ _⟩ then (if S ⟨0, Nat.zero_lt_succ _⟩ then -1 else 0) else 1) *
      monoCoeff (tailVec S) (tailVec T)

/-- Character expansion of a monomial: `W_{c_S}(x) = 2^{|S|} x^S`. -/
theorem monomial_walsh : {n : Nat} → (S x : Vec n) →
    walsh (monoCoeff S) x = (2 : Int) ^ wt S * (if subB S x then 1 else 0)
  | 0, _, _ => rfl
  | m + 1, S, x => by
    have ih := monomial_walsh (tailVec S) (tailVec x)
    unfold walsh at ih ⊢
    show sumVecs (fun T => monoCoeff S (consVec false T) * sign (dot x (consVec false T))) +
      sumVecs (fun T => monoCoeff S (consVec true T) * sign (dot x (consVec true T))) = _
    have h0 : ∀ T : Vec m, monoCoeff S (consVec false T) * sign (dot x (consVec false T)) =
        monoCoeff (tailVec S) T * sign (dot (tailVec x) T) := by
      intro T
      show (if consVec false T ⟨0, Nat.zero_lt_succ m⟩ then
          (if S ⟨0, Nat.zero_lt_succ m⟩ then -1 else 0) else 1) *
          monoCoeff (tailVec S) (tailVec (consVec false T)) *
        sign (xor (x ⟨0, Nat.zero_lt_succ m⟩ && consVec false T ⟨0, Nat.zero_lt_succ m⟩)
          (dot (tailVec x) (tailVec (consVec false T)))) = _
      rw [tailVec_cons, consVec_head]
      simp
    have h1 : ∀ T : Vec m, monoCoeff S (consVec true T) * sign (dot x (consVec true T)) =
        (if S ⟨0, Nat.zero_lt_succ m⟩ then -1 else 0) * sign (x ⟨0, Nat.zero_lt_succ m⟩) *
          (monoCoeff (tailVec S) T * sign (dot (tailVec x) T)) := by
      intro T
      show (if consVec true T ⟨0, Nat.zero_lt_succ m⟩ then
          (if S ⟨0, Nat.zero_lt_succ m⟩ then -1 else 0) else 1) *
          monoCoeff (tailVec S) (tailVec (consVec true T)) *
        sign (xor (x ⟨0, Nat.zero_lt_succ m⟩ && consVec true T ⟨0, Nat.zero_lt_succ m⟩)
          (dot (tailVec x) (tailVec (consVec true T)))) = _
      rw [tailVec_cons, consVec_head, Bool.and_true, sign_xor]
      simp only [↓reduceIte]; int_ring
    rw [sumVecs_congr h0, sumVecs_congr h1, sumVecs_mul_left, ih]
    show _ = (2 : Int) ^ ((if S ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) + wt (tailVec S)) *
      (if ((!(S ⟨0, Nat.zero_lt_succ m⟩) || x ⟨0, Nat.zero_lt_succ m⟩) &&
        subB (tailVec S) (tailVec x)) then 1 else 0)
    have hp1 : (2 : Int) ^ (1 + wt (tailVec S)) = 2 * (2 : Int) ^ wt (tailVec S) := by
      rw [Nat.add_comm, Int.pow_succ, Int.mul_comm]
    have hp0 : (2 : Int) ^ (0 + wt (tailVec S)) = (2 : Int) ^ wt (tailVec S) := by
      rw [Nat.zero_add]
    generalize (2 : Int) ^ wt (tailVec S) = M at hp1 hp0 ⊢
    cases S ⟨0, Nat.zero_lt_succ m⟩ <;> cases x ⟨0, Nat.zero_lt_succ m⟩ <;>
      cases subB (tailVec S) (tailVec x) <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_or,
        Bool.false_or, Bool.true_and, Bool.false_and, hp1, hp0, sign] <;> omega

/-- A monomial of degree `|S|` has `r`-fold integer differences divisible by `2^(r - |S|)`. -/
theorem monomial_diffs_dvd {n : Nat} (S : Vec n) (ds : List (Vec n)) (hds : wt S ≤ ds.length)
    (a : Vec n) :
    (2 : Int) ^ (ds.length - wt S) ∣ diffs ds (fun x => if subB S x then 1 else 0) a := by
  obtain ⟨z, hz⟩ := diffs_walsh_dvd ds (monoCoeff S) a
  have e : diffs ds (walsh (monoCoeff S)) a =
      (2 : Int) ^ wt S * diffs ds (fun x => if subB S x then 1 else 0) a := by
    rw [diffs_congr ds (fun x => monomial_walsh S x) a, diffs_mul_left]
  have hsplit : (2 : Int) ^ ds.length = (2 : Int) ^ wt S * (2 : Int) ^ (ds.length - wt S) := by
    rw [← int_pow_add]; congr 1; omega
  rw [e, hsplit, Int.mul_assoc] at hz
  exact ⟨z, Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos _)) hz⟩

theorem diffs_add' {n : Nat} (ds : List (Vec n)) (f g : Vec n → Int) (a : Vec n) :
    diffs ds (fun x => f x + g x) a = diffs ds f a + diffs ds g a := by
  have e : ∀ x, f x + g x = f x - (-1) * g x := fun x => by omega
  rw [diffs_congr ds e a, diffs_sub, diffs_mul_left]; omega

/-- Integer lift `L = ∑ m_i` of a Boolean polynomial given by its list of monomial supports. -/
def monoSum {n : Nat} : List (Vec n) → Vec n → Int
  | [], _ => 0
  | S :: Ss, x => (if subB S x then 1 else 0) + monoSum Ss x

/-- The Boolean polynomial `P = ∑ m_i` over `F_2`. -/
def phasePoly {n : Nat} : List (Vec n) → Vec n → Bool
  | [], _ => false
  | S :: Ss, x => xor (subB S x) (phasePoly Ss x)

theorem parSign_monoSum {n : Nat} (Ss : List (Vec n)) (x : Vec n) :
    parSign (monoSum Ss x) = sign (phasePoly Ss x) := by
  induction Ss with
  | nil => rfl
  | cons S Ss ih =>
    show parSign ((if subB S x then 1 else 0) + monoSum Ss x) =
      sign (xor (subB S x) (phasePoly Ss x))
    rw [sign_xor, ← ih]; unfold parSign
    cases subB S x <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      (by_cases h : monoSum Ss x % 2 = 0 <;> simp only [h, ↓reduceIte] <;>
        (first | (rw [if_pos (by omega)]; rfl) | (rw [if_neg (by omega)]; rfl)))

/-- Sums of monomials of degree at most `k` have `(k+2)`-fold integer differences divisible by 4. -/
theorem monoSum_diffs_dvd {n k : Nat} (Ss : List (Vec n)) (hdeg : ∀ S ∈ Ss, wt S ≤ k)
    (ds : List (Vec n)) (hlen : ds.length = k + 2) (a : Vec n) :
    (4 : Int) ∣ diffs ds (monoSum Ss) a := by
  induction Ss with
  | nil =>
    have hne : ds ≠ [] := by intro h; simp [h] at hlen
    have : diffs ds (monoSum []) a = 0 := diffs_const ds hne 0 a
    rw [this]; exact ⟨0, rfl⟩
  | cons S Ss ih =>
    have e : diffs ds (monoSum (S :: Ss)) a =
        diffs ds (fun x => if subB S x then 1 else 0) a + diffs ds (monoSum Ss) a :=
      diffs_add' ds _ _ a
    rw [e]
    have h1 := monomial_diffs_dvd S ds (by have := hdeg S (List.mem_cons_self _ _); omega) a
    have h4 : (4 : Int) ∣ (2 : Int) ^ (ds.length - wt S) := by
      have := hdeg S (List.mem_cons_self _ _)
      exact two_pow_dvd_of_le (a := 2) (by omega)
    exact Int.dvd_add (Int.dvd_trans h4 h1)
      (ih (fun S' hS' => hdeg S' (List.mem_cons_of_mem _ hS')))

theorem carry_key (l : Int) : 8 ∣ parSign l - 1 + 2 * l - 2 * (l * (l - 1)) := by
  have h := Int.emod_add_ediv l 4
  generalize l / 4 = q at h
  have hr : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3 := by omega
  unfold parSign
  rcases hr with hr | hr | hr | hr <;> rw [hr] at h <;> subst h
  · rw [if_pos (by omega)]
    exact ⟨2 * q - 4 * (q * q), by int_ring⟩
  · rw [if_neg (by omega)]
    exact ⟨-(4 * (q * q)), by int_ring⟩
  · rw [if_pos (by omega)]
    exact ⟨-(4 * (q * q)) - 2 * q, by int_ring⟩
  · rw [if_neg (by omega)]
    exact ⟨-(4 * (q * q)) - 4 * q - 1, by int_ring⟩

theorem even_mul_pred (l : Int) : 2 ∣ l * (l - 1) := by
  rcases (show l % 2 = 0 ∨ l % 2 = 1 by omega) with h | h
  · obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h
    exact ⟨c * (l - 1), by rw [hc]; int_ring⟩
  · obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero (show (l - 1) % 2 = 0 by omega)
    exact ⟨l * c, by rw [hc]; int_ring⟩

/-- **Theorem 10.1 (defect–carry coset).** Let `g` be odd-integer valued, `s = 2^k`, `t` odd,
    `k + 3 ≤ n`, and write `W_g = s (t (-1)^L + 4 r)` where `L` is an integer lift of the phase
    whose `(k+2)`-fold differences are divisible by 4 (true for any sum of monomials of degree
    `≤ k`, `monoSum_diffs_dvd`). Then with `D = r mod 2` and the carry `C_P = C(L, 2) mod 2`,
      `D + C_P ∈ RM(k+1, n)`:  every `(k+2)`-fold difference of `r + L(L-1)/2` is even. -/
theorem defect_carry_coset {n k : Nat} (hkn : k + 3 ≤ n) (g : Vec n → Int)
    (hodd : ∀ x, g x % 2 = 1) (t : Int) (ht : t % 2 = 1) (L r : Vec n → Int)
    (hL : ∀ ds : List (Vec n), ds.length = k + 2 → ∀ a, (4 : Int) ∣ diffs ds L a)
    (hX : ∀ a, walsh g a = (2 : Int) ^ k * (t * parSign (L a) + 4 * r a)) :
    ∀ ds : List (Vec n), ds.length = k + 2 → ∀ a,
      diffs ds (fun x => r x + L x * (L x - 1) / 2) a % 2 = 0 := by
  intro ds hlen a
  have hne : ds ≠ [] := by intro h; simp [h] at hlen
  -- (k+2)-fold differences of `X = W / s` are divisible by 8 (Lemma 1.2)
  have hW := diffs_walsh_odd_dvd g hodd ds (by omega) a
  rw [hlen] at hW
  have hWX : diffs ds (walsh g) a =
      (2 : Int) ^ k * diffs ds (fun x => t * parSign (L x) + 4 * r x) a := by
    rw [diffs_congr ds hX a, diffs_mul_left]
  obtain ⟨z, hz⟩ := hW
  rw [hWX] at hz
  have e8 : (2 : Int) ^ (k + 2 + 1) = (2 : Int) ^ k * 8 := by
    rw [show k + 2 + 1 = k + 3 by omega, int_pow_add]; rfl
  rw [e8, Int.mul_assoc] at hz
  have hX8 := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos k)) hz
  -- pointwise: `X - t + 2tL - 4(r + C(L,2)) ≡ 0 (mod 8)`
  have hpt : ∀ x, (8 : Int) ∣ (t * parSign (L x) + 4 * r x - t + 2 * t * L x) -
      4 * (r x + L x * (L x - 1) / 2) := by
    intro x
    obtain ⟨m, hm⟩ := carry_key (L x)
    obtain ⟨e, he⟩ := even_mul_pred (L x)
    have hC : L x * (L x - 1) / 2 = e := by rw [he]; exact Int.mul_ediv_cancel_left _ (by decide)
    have hps : parSign (L x) = 8 * m + 1 - 2 * L x + 4 * e := by omega
    obtain ⟨c, hc⟩ : ∃ c, t = 2 * c + 1 := ⟨t / 2, by omega⟩
    rw [hC, hps, hc]
    exact ⟨(2 * c + 1) * m + e * c, by int_ring⟩
  have hdiv := diffs_dvd_of_pointwise_dvd ds hpt a
  have hlin : diffs ds (fun x => (t * parSign (L x) + 4 * r x - t + 2 * t * L x) -
      4 * (r x + L x * (L x - 1) / 2)) a =
      diffs ds (fun x => t * parSign (L x) + 4 * r x) a + 2 * t * diffs ds L a -
        4 * diffs ds (fun x => r x + L x * (L x - 1) / 2) a := by
    rw [diffs_sub, diffs_add', diffs_sub, diffs_const ds hne t a, diffs_mul_left, diffs_mul_left]
    omega
  rw [hlin, hX8] at hdiv
  obtain ⟨w, hw⟩ := hL ds hlen a
  rw [hw] at hdiv
  obtain ⟨v, hv⟩ := hdiv
  have : 2 * t * (4 * w) = 8 * (t * w) := by int_ring
  omega

/-- Theorem 10.1 for a phase written as a sum of monomials of degree at most `k`: the defect
    field differs from the carry polynomial `C_P = ∑_{i<j} m_i m_j` by a code word of
    `RM(k+1, n)`. Here `(-1)^P = parSign (monoSum Ss)` (`parSign_monoSum`). -/
theorem defect_carry_coset_poly {n k : Nat} (hkn : k + 3 ≤ n) (g : Vec n → Int)
    (hodd : ∀ x, g x % 2 = 1) (t : Int) (ht : t % 2 = 1) (Ss : List (Vec n))
    (hdeg : ∀ S ∈ Ss, wt S ≤ k) (r : Vec n → Int)
    (hX : ∀ a, walsh g a = (2 : Int) ^ k * (t * sign (phasePoly Ss a) + 4 * r a)) :
    ∀ ds : List (Vec n), ds.length = k + 2 → ∀ a,
      diffs ds (fun x => r x + monoSum Ss x * (monoSum Ss x - 1) / 2) a % 2 = 0 :=
  defect_carry_coset hkn g hodd t ht (monoSum Ss) r
    (fun ds hlen a => monoSum_diffs_dvd Ss hdeg ds hlen a)
    (fun a => by rw [parSign_monoSum]; exact hX a)

/-! ### 9.11 The unified phase–defect field (Chapter 11) -/

/-- **Identity (11.1).** With `X = tτ + 4r` and `τ = ±1`: `t² - X² = 8 e` where
    `e = -tτr - 2r²`, and `e ≡ r ≡ D (mod 2)` for odd `t`. -/
theorem energy_field (t τ r : Int) (hτ : τ = 1 ∨ τ = -1) (ht : t % 2 = 1) :
    t * t - (t * τ + 4 * r) * (t * τ + 4 * r) = 8 * (-(t * τ * r) - 2 * (r * r)) ∧
    (-(t * τ * r) - 2 * (r * r)) % 2 = r % 2 := by
  obtain ⟨c, hc⟩ : ∃ c, t = 2 * c + 1 := ⟨t / 2, by omega⟩
  rcases hτ with rfl | rfl
  · refine ⟨by int_ring, ?_⟩
    rw [hc]
    have e : -((2 * c + 1) * 1 * r) - 2 * (r * r) = -r - 2 * (c * r + r * r) := by int_ring
    rw [e]; omega
  · refine ⟨by int_ring, ?_⟩
    rw [hc]
    have e : -((2 * c + 1) * -1 * r) - 2 * (r * r) = r + 2 * (c * r - r * r) := by int_ring
    rw [e]; omega

/-- Cross-correlation `(U * V)(a) = ∑_y U(y) V(y + a)`. -/
def conv2 {n : Nat} (U V : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun y => U y * V (xorVec y a))

theorem conv2_comm {n : Nat} (U V : Vec n → Int) (a : Vec n) :
    conv2 V U a = conv2 U V a := by
  unfold conv2
  have hs := sumVecs_xor_shift a (fun y => V y * U (xorVec y a))
  rw [← hs]; apply sumVecs_congr; intro y
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right, Int.mul_comm]

/-- **Theorem 11.1, phase–defect form.** A field `s (tτ + 4r)` is the Walsh spectrum of a Boolean
    function iff `s² (t² (τ*τ) + 8t (τ*r) + 16 (r*r)) = N² δ₀`. -/
theorem master_phase_defect {n : Nat} (s t : Int) (τ r : Vec n → Int) :
    (∃ F : Vec n → Bool, ∀ a, s * (t * τ a + 4 * r a) = walshBool F a) ↔
      ∀ a, s * s * (t * t * conv τ a + 8 * t * conv2 τ r a + 16 * conv r a) =
        if isZeroVec a then (2 : Int) ^ n * (2 : Int) ^ n else 0 := by
  have hc : ∀ a, conv (fun a => s * (t * τ a + 4 * r a)) a =
      s * s * (t * t * conv τ a + 8 * t * conv2 τ r a + 16 * conv r a) := by
    intro a
    have h2 := conv2_comm τ r a
    unfold conv2 at h2
    unfold conv conv2
    have e : ∀ y, s * (t * τ y + 4 * r y) * (s * (t * τ (xorVec y a) + 4 * r (xorVec y a))) =
        s * s * (t * t * (τ y * τ (xorVec y a)) + 4 * t * (τ y * r (xorVec y a)) +
          4 * t * (r y * τ (xorVec y a)) + 16 * (r y * r (xorVec y a))) := by
      intro y; rw [show (16 : Int) = 4 * 4 from rfl]; int_ring
    rw [sumVecs_congr e, sumVecs_mul_left, sumVecs_add, sumVecs_add, sumVecs_add,
      sumVecs_mul_left, sumVecs_mul_left, sumVecs_mul_left, sumVecs_mul_left, h2]
    generalize sumVecs (fun y => τ y * τ (xorVec y a)) = A
    generalize sumVecs (fun y => τ y * r (xorVec y a)) = Bc
    generalize sumVecs (fun y => r y * r (xorVec y a)) = C
    congr 1
    simp only [Int.mul_assoc]; omega
  have := master_convolution (fun a => s * (t * τ a + 4 * r a))
  constructor
  · intro hF a; rw [← hc]; exact this.mp hF a
  · intro h; exact this.mpr (fun a => by rw [hc]; exact h a)

/-- Pointwise aligned-level bounds `0 ≤ j ≤ u`, i.e. `0 ≤ j` and `2 s j ≤ B - s`. -/
theorem aligned_j_bounds {s B t W τ : Int} (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1) (hc : -B ≤ W ∧ W ≤ B) (hτ : τ = 1 ∨ τ = -1)
    (hcong : (B - W * τ) % (4 * s) = 0) :
    0 ≤ (B - W * τ) / (4 * s) ∧ 2 * s * ((B - W * τ) / (4 * s)) ≤ B - s := by
  have ed := Int.emod_add_ediv (B - W * τ) (4 * s)
  rw [hcong, Int.zero_add] at ed
  generalize (B - W * τ) / (4 * s) = j at ed ⊢
  have hWτ : -B ≤ W * τ ∧ W * τ ≤ B := by
    rcases hτ with h | h <;> rw [h] <;> constructor <;> omega
  have hj : 0 ≤ j := by
    apply Classical.byContradiction; intro hn
    have : 4 * s * j ≤ 4 * s * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  refine ⟨hj, ?_⟩
  have ht' := Int.emod_add_ediv t 2
  rw [ht] at ht'
  generalize t / 2 = c at ht'
  apply Classical.byContradiction; intro hn
  have e1 : B = s * (2 * c + 1) := by rw [hB, ← ht']; int_ring
  have hlo : s * (2 * c) < s * (2 * j) := by
    have : s * (2 * c) = B - s := by rw [e1]; int_ring
    have : s * (2 * j) = 2 * s * j := by int_ring
    omega
  have hhi : s * (2 * j) ≤ s * (2 * c + 1) := by
    have : s * (2 * j) = 2 * s * j := by int_ring
    have : 4 * s * j = 2 * (2 * s * j) := by int_ring
    omega
  have hl := Int.lt_of_mul_lt_mul_left hlo (by omega)
  have hh := Int.le_of_mul_le_mul_left hhi (by omega)
  omega

/-- **Theorem 11.2 (coupled rank–correlation), core inequality.** For `t = 4c + 1` every odd
    aligned level `j` costs at least `8 s (B - 3s)` in the two-budget identity, so
      `2s ‖W_τ‖₁ ≥ 2s N B - N E + 8 s (B - 3s) · #{a : j_a odd}`,
    i.e. `‖W_τ‖₁/N ≥ B - E/(2s) + 4 (B - 3s) |supp D| / N`. With `|supp D| ≥ N b/(16 s)` from a
    rank bound `b` this is the stated `B - E/(2s) + b (B - 3s)/(4s)`. -/
theorem coupled_rank_correlation {n : Nat} (F : Vec n → Bool) (τ : Vec n → Int)
    (hτ : ∀ a, τ a = 1 ∨ τ a = -1) (s B c : Int) (hs : 0 < s) (hB : B = s * (4 * c + 1))
    (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hcong : ∀ a, (B - walshBool F a * τ a) % (4 * s) = 0) :
    2 * s * (2 : Int) ^ n * B - (2 : Int) ^ n * (B * B - (2 : Int) ^ n) +
        8 * s * (B - 3 * s) *
          sumVecs (fun a => if ((B - walshBool F a * τ a) / (4 * s)) % 2 = 1 then 1 else 0) ≤
      2 * s * sumVecs (fun x => iabs (walsh τ x)) := by
  have hid := two_budget_identity F τ hτ s B hcong
  have h1 : 0 ≤ sumVecs (fun x => iabs (walsh τ x) - sign (F x) * walsh τ x) := by
    have := sumVecs_mono (fun x => show (0 : Int) ≤ iabs (walsh τ x) - sign (F x) * walsh τ x by
      have := iabs_ge_mul_sign (F x) (walsh τ x); omega)
    rw [sumVecs_const, Int.mul_zero] at this; exact this
  have hpt : ∀ a, 8 * s * (B - 3 * s) *
      (if ((B - walshBool F a * τ a) / (4 * s)) % 2 = 1 then 1 else 0) ≤
      8 * s * ((B - walshBool F a * τ a) / (4 * s)) *
        (B - s - 2 * s * ((B - walshBool F a * τ a) / (4 * s))) := by
    intro a
    have hb := aligned_j_bounds (t := 4 * c + 1) hs hB (by omega) (hcap a) (hτ a) (hcong a)
    generalize (B - walshBool F a * τ a) / (4 * s) = j at hb ⊢
    have hjc : j ≤ 2 * c := by
      have : s * (2 * j) ≤ s * (4 * c) := by
        have : B - s = s * (4 * c) := by rw [hB]; int_ring
        have : s * (2 * j) = 2 * s * j := by int_ring
        omega
      have := Int.le_of_mul_le_mul_left this hs; omega
    have e2 : 8 * s * j * (B - s - 2 * s * j) = 16 * (s * s) * (j * (2 * c - j)) := by
      rw [hB]; int_ring
    rw [e2]
    have hss : 0 ≤ 16 * (s * s) := Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) (by omega))
    by_cases hodd : j % 2 = 1
    · rw [if_pos hodd, Int.mul_one]
      have e3 : 8 * s * (B - 3 * s) = 16 * (s * s) * (2 * c - 1) := by rw [hB]; int_ring
      rw [e3]
      have hjj : 2 * c - 1 ≤ j * (2 * c - j) := by
        have := Int.mul_nonneg (show 0 ≤ j - 1 by omega) (show 0 ≤ 2 * c - 1 - j by omega)
        have e : (j - 1) * (2 * c - 1 - j) = j * (2 * c - j) - (2 * c - 1) := by int_ring
        omega
      exact Int.mul_le_mul_of_nonneg_left hjj hss
    · rw [if_neg hodd, Int.mul_zero]
      exact Int.mul_nonneg hss (Int.mul_nonneg hb.1 (by omega))
  have h2 := sumVecs_mono hpt
  rw [sumVecs_mul_left] at h2
  have m := Int.mul_nonneg (show 0 ≤ 2 * s by omega) h1
  have e : 2 * s * (2 : Int) ^ n * B = 2 * s * ((2 : Int) ^ n * B) := by rw [Int.mul_assoc]
  rw [e]
  generalize sumVecs (fun x => iabs (walsh τ x)) = L at hid ⊢
  generalize 2 * s * sumVecs (fun x => iabs (walsh τ x) - sign (F x) * walsh τ x) = Z at hid m
  have e2 : 2 * s * (L - (2 : Int) ^ n * B) = 2 * s * L - 2 * s * ((2 : Int) ^ n * B) := by
    rw [Int.mul_sub]
  omega

/-! ### 9.12 Lifted moments (Theorem 12.1, entrywise) -/

theorem odd_mul_dvd_two {t x : Int} (ht : t % 2 = 1) (h : 2 ∣ t * x) : 2 ∣ x := by
  obtain ⟨c, hc⟩ : ∃ c, t = 2 * c + 1 := ⟨t / 2, by omega⟩
  rw [hc] at h
  have e : (2 * c + 1) * x = 2 * (c * x) + x := by int_ring
  rw [e] at h; obtain ⟨u, hu⟩ := h
  exact ⟨u - c * x, by omega⟩

/-- **Theorem 12.1 (lifted moment identity), entrywise.** Let `W_g = s (tτ + 4r)` with `g`
    odd-integer valued, `s = 2^k`, `t` odd. On every affine frequency flat `A = a0 + H` of
    dimension `d < n` with `d ≥ k + p + 1`, the moment `∑_A τ` is divisible by 4 and
      `∑_A r ≡ -(t/4) ∑_A τ  (mod 2^p)`.
    Each entry of the moment matrices `∑_A r v vᵀ`, `∑_A τ v vᵀ` is such a moment over a coordinate
    subflat of dimension `≥ d - 2ℓ`, which gives the matrix congruence of Theorem 12.1. -/
theorem lifted_moment {n k p d : Nat} (hdn : d < n) (hkd : k + p + 1 ≤ d) (g : Vec n → Int)
    (hodd : ∀ x, g x % 2 = 1) (t : Int) (ht : t % 2 = 1) (τ r : Vec n → Int)
    (hX : ∀ a, walsh g a = (2 : Int) ^ k * (t * τ a + 4 * r a))
    (H : Vec n → Bool) (hH : IsSubspace H) (hcard : card H = (2 : Int) ^ d) (a0 : Vec n) :
    (4 : Int) ∣ sumVecs (fun h => if H h then τ (xorVec a0 h) else 0) ∧
    (2 : Int) ^ p ∣ sumVecs (fun h => if H h then r (xorVec a0 h) else 0) +
      t * (sumVecs (fun h => if H h then τ (xorVec a0 h) else 0) / 4) := by
  have hT := affine_flat_transport_dvd hdn g hodd H hH hcard a0 zeroVec
  have e : ∀ h, (if H h then walsh g (xorVec a0 h) * sign (dot h zeroVec) else 0) =
      (2 : Int) ^ k * (t * (if H h then τ (xorVec a0 h) else 0) +
        4 * (if H h then r (xorVec a0 h) else 0)) := by
    intro h; cases H h
    · simp
    · simp only [↓reduceIte]; rw [dot_zero_right, hX]; show _ * 1 = _; rw [Int.mul_one]
  rw [sumVecs_congr e, sumVecs_mul_left, sumVecs_add, sumVecs_mul_left, sumVecs_mul_left] at hT
  generalize sumVecs (fun h => if H h then τ (xorVec a0 h) else 0) = St at hT ⊢
  generalize sumVecs (fun h => if H h then r (xorVec a0 h) else 0) = Sr at hT ⊢
  have hsplit : (2 : Int) ^ (d + 1) = (2 : Int) ^ k * ((2 : Int) ^ p * 4 * (2 : Int) ^ (d - k - p - 1)) := by
    rw [show (4 : Int) = 2 ^ 2 from rfl, ← int_pow_add, ← int_pow_add, ← int_pow_add]
    congr 1; omega
  obtain ⟨w, hw⟩ := hT
  rw [hsplit, Int.mul_assoc] at hw
  have hw' := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos k)) hw
  -- `t St + 4 Sr = 2^(p+2) w'`
  have hw2 : t * St + 4 * Sr = 4 * ((2 : Int) ^ p * ((2 : Int) ^ (d - k - p - 1) * w)) := by
    rw [hw', Int.mul_comm ((2 : Int) ^ p) 4, Int.mul_assoc, Int.mul_assoc]
  generalize (2 : Int) ^ (d - k - p - 1) * w = w' at hw2
  have h2 : (2 : Int) ∣ St := odd_mul_dvd_two ht ⟨2 * ((2 : Int) ^ p * w') - 2 * Sr, by omega⟩
  obtain ⟨σ, hσ⟩ := h2
  have h4 : (2 : Int) ∣ σ := by
    apply odd_mul_dvd_two ht
    have : t * St = 2 * (t * σ) := by rw [hσ]; int_ring
    exact ⟨(2 : Int) ^ p * w' - Sr, by omega⟩
  obtain ⟨σ', hσ'⟩ := h4
  have hSt : St = 4 * σ' := by omega
  refine ⟨⟨σ', hSt⟩, ⟨w', ?_⟩⟩
  rw [hSt, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hSt] at hw2
  have e4 : t * (4 * σ') + 4 * Sr = 4 * (Sr + t * σ') := by int_ring
  rw [e4] at hw2
  exact Int.eq_of_mul_eq_mul_left (by decide) hw2

/-! ### 9.13 Theorem 3.1 in autocorrelation form -/

/-- Integer autocorrelation `N R_P(h)` of the phase sign `τ = (-1)^{P0}`, `P0(a) = ⌊W(a)/2s⌋ mod 2`
    (the constant shift `u` of the normalized phase cancels in `τ(a) τ(a+h)`). -/
def phaseAutoc {n : Nat} (W : Vec n → Int) (s : Int) (h : Vec n) : Int :=
  sumVecs (fun a => sign (decide ((W a / (2 * s)) % 2 = 1)) *
    sign (decide ((W (xorVec a h) / (2 * s)) % 2 = 1)))

theorem agree_sign {s W W' ε : Int} (hs : 0 < s) (hr : W % (2 * s) = s)
    (hr' : W' % (2 * s) = s) (hε : ε = 1 ∨ ε = -1) :
    2 * (if (W - ε * W') % (4 * s) = 0 then (1 : Int) else 0) =
      1 + ε * (sign (decide ((W / (2 * s)) % 2 = 1)) * sign (decide ((W' / (2 * s)) % 2 = 1))) := by
  have e := Int.emod_add_ediv W (2 * s); rw [hr] at e
  have e' := Int.emod_add_ediv W' (2 * s); rw [hr'] at e'
  generalize W / (2 * s) = q at e ⊢
  generalize W' / (2 * s) = q' at e' ⊢
  have hcrit : ∀ x : Int, (2 * s * x) % (4 * s) = 0 ↔ x % 2 = 0 := by
    intro x; constructor
    · intro h0
      obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
      have : 2 * s * x = 2 * s * (2 * c) := by rw [hc]; int_ring
      have := Int.eq_of_mul_eq_mul_left (by omega) this
      omega
    · intro h0
      obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero h0
      rw [hc]; exact Int.emod_eq_zero_of_dvd ⟨c, by int_ring⟩
  rcases hε with rfl | rfl
  · have hd : W - 1 * W' = 2 * s * (q - q') := by rw [← e, ← e']; int_ring
    rw [hd]
    by_cases h1 : q % 2 = 1 <;> by_cases h2 : q' % 2 = 1
    · rw [if_pos ((hcrit _).mpr (by omega))]; simp [h1, h2, sign]
    · rw [if_neg (fun h => by have := (hcrit _).mp h; omega)]; simp [h1, h2, sign]
    · rw [if_neg (fun h => by have := (hcrit _).mp h; omega)]; simp [h1, h2, sign]
    · rw [if_pos ((hcrit _).mpr (by omega))]; simp [h1, h2, sign]
  · have hd : W - -1 * W' = 2 * s * (q + q' + 1) := by rw [← e, ← e']; int_ring
    rw [hd]
    by_cases h1 : q % 2 = 1 <;> by_cases h2 : q' % 2 = 1
    · rw [if_neg (fun h => by have := (hcrit _).mp h; omega)]; simp [h1, h2, sign]
    · rw [if_pos ((hcrit _).mpr (by omega))]; simp [h1, h2, sign]
    · rw [if_pos ((hcrit _).mpr (by omega))]; simp [h1, h2, sign]
    · rw [if_neg (fun h => by have := (hcrit _).mp h; omega)]; simp [h1, h2, sign]

/-- **Theorem 3.1 (directional phase rigidity), monograph form.** For odd-integer-valued `g`
    with `W_g ≡ s (mod 2s)` and `|W_g| ≤ B`, and every `h ≠ 0`,
      `s B |N R_P(h)| ≤ N E`,   i.e. `|R_P(h)| ≤ E / (s B)`,  `E = B² - N`. -/
theorem directional_autocorrelation {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1)
    (s B : Int) (hs : 0 < s)
    (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B)
    (hres : ∀ a, walsh g a % (2 * s) = s)
    (h : Vec n) (hh : h ≠ zeroVec) :
    s * B * iabs (phaseAutoc (walsh g) s h) ≤ (2 : Int) ^ n * (B * B - (2 : Int) ^ n) := by
  have hsB := s_le_of_res hs (hcap zeroVec) (hres zeroVec)
  have key : ∀ ε : Int, (ε = 1 ∨ ε = -1) →
      s * B * (ε * phaseAutoc (walsh g) s h) ≤ (2 : Int) ^ n * (B * B - (2 : Int) ^ n) := by
    intro ε hε
    have hd := directional_rigidity g hodd s B hs hcap hres h hh ε hε
    have h2 : sumVecs (fun a => 2 * (if (walsh g a - ε * walsh g (xorVec a h)) % (4 * s) = 0
          then (1 : Int) else 0)) =
        sumVecs (fun a => 1 + ε * (sign (decide ((walsh g a / (2 * s)) % 2 = 1)) *
          sign (decide ((walsh g (xorVec a h) / (2 * s)) % 2 = 1)))) :=
      sumVecs_congr (fun a => agree_sign hs (hres a) (hres (xorVec a h)) hε)
    rw [sumVecs_add, sumVecs_const, sumVecs_mul_left, sumVecs_mul_left] at h2
    have hA : 2 * agreeCount g s h ε - (2 : Int) ^ n = ε * phaseAutoc (walsh g) s h := by
      unfold agreeCount phaseAutoc; omega
    rw [← hA]
    generalize agreeCount g s h ε = A at hd ⊢
    generalize (2 : Int) ^ n = N at hd ⊢
    have hBpos : 0 < B := by omega
    apply Int.le_of_mul_le_mul_left _ hBpos
    have k2 : B * (N * (B * B - N)) - B * (s * B * (2 * A - N)) =
        ((B - s) * (N * (B * B) - N * N) + 2 * s * (B * B) * (N - A)) - s * (N * N) := by
      int_ring
    omega
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  rw [Int.one_mul] at k1
  rw [Int.neg_mul, Int.one_mul] at k2
  unfold iabs; split
  · exact k1
  · exact k2

/-! ### 9.14 Degree calculus and Reed–Muller duality (Lemma 1.3) -/

/-- `deg f ≤ r` over `F₂` for an integer lift `f`: every `(r+1)`-fold difference is even. -/
def DegLe {n : Nat} (r : Nat) (f : Vec n → Int) : Prop :=
  ∀ ds : List (Vec n), ds.length = r + 1 → ∀ a, diffs ds f a % 2 = 0

def DegLt {n : Nat} (r : Nat) (f : Vec n → Int) : Prop :=
  ∀ ds : List (Vec n), r ≤ ds.length → ∀ a, (2 : Int) ∣ diffs ds f a

theorem diffs_append {n : Nat} : (ds es : List (Vec n)) → (f : Vec n → Int) → ∀ a,
    diffs (ds ++ es) f a = diffs es (diffs ds f) a
  | [], es, f, a => diffs_congr es (fun _ => rfl) a
  | d :: ds, es, f, a => by
    show diffs (ds ++ es) (diff d f) a = _
    rw [diffs_append ds es (diff d f) a]
    exact diffs_congr es (fun _ => rfl) a

theorem diffs_shift {n : Nat} : (ds : List (Vec n)) → (f : Vec n → Int) → (e a : Vec n) →
    diffs ds (fun x => f (xorVec x e)) a = diffs ds f (xorVec a e)
  | [], _, _, _ => rfl
  | d :: ds, f, e, a => by
    show diffs ds (diff d (fun x => f (xorVec x e))) a = diffs ds (diff d f) (xorVec a e)
    rw [← diffs_shift ds (diff d f) e a]
    apply diffs_congr ds; intro x
    simp only [diff]
    rw [xorVec_assoc, xorVec_assoc, xorVec_comm d e]

theorem diffs_diff {n : Nat} (ds : List (Vec n)) (d : Vec n) (f : Vec n → Int) (a : Vec n) :
    diffs ds (diff d f) a = diffs ds f a - diffs ds f (xorVec a d) := by
  unfold diff; rw [diffs_sub, diffs_shift]

theorem degLt_of_degLe {n r : Nat} {f : Vec n → Int} (h : DegLe r f) : DegLt (r + 1) f := by
  intro ds hds a
  rw [← List.take_append_drop (r + 1) ds, diffs_append]
  apply diffs_dvd_of_pointwise_dvd
  intro x
  apply Int.dvd_of_emod_eq_zero
  exact h _ (by simp; omega) x

theorem degLe_of_degLt {n r : Nat} {f : Vec n → Int} (h : DegLt (r + 1) f) : DegLe r f :=
  fun ds hds a => Int.emod_eq_zero_of_dvd (h ds (by omega) a)

theorem degLt_mono {n r s : Nat} {f : Vec n → Int} (h : DegLt r f) (hrs : r ≤ s) :
    DegLt s f := fun ds hds a => h ds (by omega) a

theorem degLt_mul {n : Nat} : (L : List (Vec n)) → ∀ (a b : Nat) (f g : Vec n → Int),
    DegLt (a + 1) f → DegLt (b + 1) g → a + b + 1 ≤ L.length →
    ∀ x, (2 : Int) ∣ diffs L (fun y => f y * g y) x
  | [], _, _, _, _, _, _, hl, _ => by simp at hl
  | d :: L, a, b, f, g, hf, hg, hl, x => by
    have e : ∀ y, diff d (fun y => f y * g y) y =
        f y * diff d g y + diff d f y * g (xorVec y d) := by
      intro y; simp only [diff]; int_ring
    show (2 : Int) ∣ diffs L (diff d (fun y => f y * g y)) x
    rw [diffs_congr L e x, diffs_add']
    have hlen : a + b ≤ L.length := by simp at hl; omega
    apply Int.dvd_add
    · cases b with
      | zero =>
        apply diffs_dvd_of_pointwise_dvd; intro y
        exact Int.dvd_trans (hg [d] (by simp) y) (Int.dvd_mul_left _ _)
      | succ b' =>
        exact degLt_mul L a b' f (diff d g) hf
          (fun ds hds y => hg (d :: ds) (by simp; omega) y) (by omega) x
    · cases a with
      | zero =>
        apply diffs_dvd_of_pointwise_dvd; intro y
        exact Int.dvd_trans (hf [d] (by simp) y) (Int.dvd_mul_right _ _)
      | succ a' =>
        exact degLt_mul L a' b (diff d f) (fun y => g (xorVec y d))
          (fun ds hds y => hf (d :: ds) (by simp; omega) y)
          (fun ds hds y => by rw [diffs_shift]; exact hg ds hds _) (by omega) x

/-- Degree of a product: `deg (f g) ≤ deg f + deg g`. -/
theorem degLe_mul {n a b : Nat} {f g : Vec n → Int} (hf : DegLe a f) (hg : DegLe b g) :
    DegLe (a + b) (fun x => f x * g x) :=
  degLe_of_degLt (fun ds hds x =>
    degLt_mul ds a b f g (degLt_of_degLe hf) (degLt_of_degLe hg) (by omega) x)

theorem sum_even_of_degLt : {n : Nat} → (f : Vec n → Int) → DegLt n f →
    (2 : Int) ∣ sumVecs f
  | 0, f, hf => hf [] (by simp) (fun i => Fin.elim0 i)
  | n + 1, f, hf => by
    show (2 : Int) ∣ sumVecs (fun v => f (consVec false v)) + sumVecs (fun v => f (consVec true v))
    have hh : DegLt n (fun v => diff (consVec true zeroVec) f (consVec false v)) := by
      intro ds hds v
      have := hf (consVec true zeroVec :: ds.map (consVec false)) (by simp; omega) (consVec false v)
      rw [show diffs (consVec true zeroVec :: ds.map (consVec false)) f (consVec false v) =
        diffs (ds.map (consVec false)) (diff (consVec true zeroVec) f) (consVec false v) from rfl,
        diffs_lift_cons] at this
      exact this
    have ih := sum_even_of_degLt _ hh
    have e : ∀ v : Vec n, diff (consVec true zeroVec) f (consVec false v) =
        f (consVec false v) - f (consVec true v) := by
      intro v; simp only [diff]; rw [xorVec_cons, xorVec_zero_right]; rfl
    rw [sumVecs_congr e, sumVecs_sub] at ih
    obtain ⟨c, hc⟩ := ih
    exact ⟨c + sumVecs (fun v => f (consVec true v)), by omega⟩

/-- A function of degree `< n` sums to an even number over `F₂ⁿ`. -/
theorem sum_even_of_degLe {n r : Nat} (hr : r + 1 ≤ n) (f : Vec n → Int) (hf : DegLe r f) :
    sumVecs f % 2 = 0 :=
  Int.emod_eq_zero_of_dvd (sum_even_of_degLt f (degLt_mono (degLt_of_degLe hf) hr))

def deltaInt {n : Nat} (y : Vec n) : Int := if isZeroVec y then 1 else 0

theorem diffs_delta_even {n : Nat} (L : List (Vec n)) (hL : n + 1 ≤ L.length) (y : Vec n) :
    (2 : Int) ∣ diffs L deltaInt y := by
  have hw : ∀ z : Vec n, walsh (fun _ => (1 : Int)) z = (2 : Int) ^ n * deltaInt z := by
    intro z; unfold walsh deltaInt
    have : ∀ x : Vec n, 1 * sign (dot z x) = sign (dot x z) := by intro x; rw [Int.one_mul, dot_comm]
    rw [sumVecs_congr this, sum_sign_dot_left z]
    split <;> simp
  obtain ⟨c, hc⟩ := diffs_walsh_dvd L (fun _ => (1 : Int)) y
  rw [diffs_congr L hw y, diffs_mul_left] at hc
  have hsplit : (2 : Int) ^ L.length = (2 : Int) ^ n * (2 * (2 : Int) ^ (L.length - n - 1)) := by
    rw [← Int.pow_succ', ← int_pow_add]; congr 1; omega
  rw [hsplit, Int.mul_assoc] at hc
  exact ⟨(2 : Int) ^ (L.length - n - 1) * c,
    by rw [Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos n)) hc, Int.mul_assoc]⟩

theorem diffs_kernel {n : Nat} : (ds : List (Vec n)) → (f : Vec n → Int) → (a : Vec n) →
    diffs ds f a = sumVecs (fun x => f x * diffs ds deltaInt (xorVec x a))
  | [], f, a => by
    show f a = sumVecs (fun x => f x * deltaInt (xorVec x a))
    rw [← sumVecs_xor_shift a]
    have : ∀ y, f (xorVec y a) * deltaInt (xorVec (xorVec y a) a) =
        if isZeroVec y then f (xorVec y a) else 0 := by
      intro y; rw [xorVec_assoc, xorVec_self, xorVec_zero_right]; unfold deltaInt
      split <;> simp
    rw [sumVecs_congr this, sumVecs_delta_fun, xorVec_comm, xorVec_zero_right]
  | d :: ds, f, a => by
    show diffs ds (diff d f) a = _
    rw [diffs_kernel ds (diff d f) a]
    have h2 : sumVecs (fun x => f (xorVec x d) * diffs ds deltaInt (xorVec x a)) =
        sumVecs (fun x => f x * diffs ds deltaInt (xorVec (xorVec x a) d)) := by
      rw [← sumVecs_xor_shift d (fun x => f x * diffs ds deltaInt (xorVec (xorVec x a) d))]
      apply sumVecs_congr; intro x
      congr 2
      funext i; simp only [xorVec]; cases x i <;> cases d i <;> cases a i <;> rfl
    have h1 : sumVecs (fun x => diff d f x * diffs ds deltaInt (xorVec x a)) =
        sumVecs (fun x => f x * diffs ds deltaInt (xorVec x a)) -
          sumVecs (fun x => f (xorVec x d) * diffs ds deltaInt (xorVec x a)) := by
      rw [← sumVecs_sub]; apply sumVecs_congr; intro x; simp only [diff]; int_ring
    rw [h1, h2, ← sumVecs_sub]
    apply sumVecs_congr; intro x
    show _ = f x * diffs ds (diff d deltaInt) (xorVec x a)
    rw [diffs_diff]; int_ring

/-- **Lemma 1.3 (Reed–Muller duality).** For `d < n`, `RM(d, n)^⊥ = RM(n - d - 1, n)` under the
    binary dot product: an integer lift `f` has degree `≤ n - d - 1` over `F₂` iff
    `∑_x f(x) g(x)` is even for every `g` of degree `≤ d`. -/
theorem rm_duality {n d : Nat} (hd : d < n) (f : Vec n → Int) :
    DegLe (n - d - 1) f ↔
      ∀ g : Vec n → Int, DegLe d g → sumVecs (fun x => f x * g x) % 2 = 0 := by
  constructor
  · intro hf g hg
    exact sum_even_of_degLe (r := n - d - 1 + d) (by omega) _ (degLe_mul hf hg)
  · intro h ds hds a
    rw [diffs_kernel]
    apply h
    intro es hes x
    rw [diffs_shift (es) (diffs ds deltaInt) a x, ← diffs_append]
    exact Int.emod_eq_zero_of_dvd (diffs_delta_even _ (by simp; omega) _)

/-! ### 9.15 Quadratic energy parity (Theorem 7.2) -/

/-- Energy parity `J(j) = (W(j)² - 4)/32 mod 2` of a Boolean function. -/
def energyParity {k : Nat} (p : Vec k → Bool) (j : Vec k) : Int :=
  ((walshBool p j * walshBool p j - 4) / 32) % 2

theorem odd_sq_eight {x : Int} (hx : x % 2 = 1) : ∃ m, x * x - 1 = 8 * m := by
  obtain ⟨c, rfl⟩ : ∃ c, x = 2 * c + 1 := ⟨x / 2, by omega⟩
  rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h
  · obtain ⟨e, rfl⟩ : ∃ e, c = 2 * e := ⟨c / 2, by omega⟩
    exact ⟨e * (2 * e + 1), by int_ring⟩
  · obtain ⟨e, rfl⟩ : ∃ e, c = 2 * e + 1 := ⟨c / 2, by omega⟩
    exact ⟨(2 * e + 1) * (e + 1), by int_ring⟩

/-- Signed support sum `S(z) = ∑_{p(y)=1} (-1)^{z·y}`. -/
def suppSum {k : Nat} (p : Vec k → Bool) (z : Vec k) : Int :=
  sumVecs (fun y => if p y then sign (dot z y) else 0)

theorem walshBool_suppSum {k : Nat} (p : Vec k → Bool) (z : Vec k) :
    walshBool p z = (2 : Int) ^ k * (if isZeroVec z then 1 else 0) - 2 * suppSum p z := by
  unfold walshBool walsh suppSum
  have e : ∀ y, sign (p y) * sign (dot z y) =
      sign (dot y z) - 2 * (if p y then sign (dot z y) else 0) := by
    intro y; rw [dot_comm z y]; cases p y <;> cases dot y z <;> rfl
  rw [sumVecs_congr e, sumVecs_sub, sumVecs_mul_left, sum_sign_dot_left]
  split <;> simp

theorem suppSum_odd {k : Nat} (p : Vec k → Bool) (hodd : ¬ (2 : Int) ∣ hammingWeight p)
    (z : Vec k) : suppSum p z % 2 = 1 := by
  have e : ∀ y, (if p y then sign (dot z y) else 0) =
      (if p y then 1 else 0) + 2 * (if p y && dot z y then -1 else 0) := by
    intro y; cases p y <;> cases dot z y <;> rfl
  unfold suppSum
  rw [sumVecs_congr e, sumVecs_add, sumVecs_mul_left]
  have : hammingWeight p % 2 ≠ 0 := fun h => hodd (Int.dvd_of_emod_eq_zero h)
  unfold hammingWeight at this
  omega

/-- `J(z) ≡ (S(z)² - 1)/8 (mod 2)` for `k ≥ 4`. -/
theorem energyParity_eq {k : Nat} (hk : 4 ≤ k) (p : Vec k → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) (z : Vec k) :
    ∃ F, 8 * F = suppSum p z * suppSum p z - 1 ∧ energyParity p z = F % 2 := by
  obtain ⟨F, hF⟩ := odd_sq_eight (suppSum_odd p hodd z)
  refine ⟨F, hF.symm, ?_⟩
  unfold energyParity
  rw [walshBool_suppSum]
  have hN : (2 : Int) ^ k = 16 * (2 : Int) ^ (k - 4) := by
    rw [show (16 : Int) = 2 ^ 4 from rfl, ← int_pow_add]; congr 1; omega
  rw [hN]
  generalize (2 : Int) ^ (k - 4) = Q
  generalize hS : suppSum p z = S at hF
  have key : (16 * Q * (if isZeroVec z then 1 else 0) - 2 * S) *
      (16 * Q * (if isZeroVec z then 1 else 0) - 2 * S) - 4 =
      32 * (F + 2 * ((if isZeroVec z then 1 else 0) * Q * (4 * Q - S))) := by
    split
    · rw [show (32 : Int) = 4 * 8 from rfl]; int_ring
    · rw [show (32 : Int) = 4 * 8 from rfl]; int_ring
  rw [key, Int.mul_ediv_cancel_left _ (by decide)]
  omega

theorem xorVec_right_comm {n : Nat} (a b c : Vec n) :
    xorVec (xorVec a b) c = xorVec (xorVec a c) b := by
  funext i; simp only [xorVec]; cases a i <;> cases b i <;> cases c i <;> rfl

/-- **Theorem 7.2 (quadratic energy parity).** For an odd-weight Boolean function `p` on `k ≥ 4`
    bits, the energy parity `J` has constant second differences given by the polar form
      `J(j+h+h') + J(j+h) + J(j+h') + J(j) ≡ ∑_y p(y)(h·y)(h'·y) + (c·h)(c·h')  (mod 2)`,
    `c = ∑_{p(y)=1} y`, where `c·h ≡ ∑_y p(y)(h·y)`. With `h = e_i`, `h' = e_j` this is
    `M_ij = ∑_y p(y) y_i y_j + c_i c_j`. -/
theorem quadratic_energy_parity {k : Nat} (hk : 4 ≤ k) (p : Vec k → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) (j h h' : Vec k) :
    (energyParity p (xorVec (xorVec j h) h') + energyParity p (xorVec j h) +
        energyParity p (xorVec j h') + energyParity p j) % 2 =
      (sumVecs (fun y => if p y && dot h y && dot h' y then 1 else 0) +
        sumVecs (fun y => if p y && dot h y then 1 else 0) *
          sumVecs (fun y => if p y && dot h' y then 1 else 0)) % 2 := by
  obtain ⟨F0, h0, e0⟩ := energyParity_eq hk p hodd j
  obtain ⟨F1, h1, e1⟩ := energyParity_eq hk p hodd (xorVec j h)
  obtain ⟨F2, h2, e2⟩ := energyParity_eq hk p hodd (xorVec j h')
  obtain ⟨F3, h3, e3⟩ := energyParity_eq hk p hodd (xorVec (xorVec j h) h')
  rw [e0, e1, e2, e3]
  -- class sums
  let X : Bool → Bool → Int := fun a b =>
    sumVecs (fun y => if p y && (dot h y == a) && (dot h' y == b) then sign (dot j y) else 0)
  let C : Bool → Bool → Int := fun a b =>
    sumVecs (fun y => if p y && (dot h y == a) && (dot h' y == b) then 1 else 0)
  have hS : ∀ (sh sh' : Bool) (z : Vec k),
      (∀ y, dot z y = xor (xor (dot j y) (sh && dot h y)) (sh' && dot h' y)) →
      suppSum p z = X false false + sign sh' * X false true + sign sh * X true false +
        sign sh * sign sh' * X true true := by
    intro sh sh' z hz
    simp only [X]
    rw [← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_add,
      ← sumVecs_add, ← sumVecs_add]
    unfold suppSum; apply sumVecs_congr; intro y; rw [hz y]
    cases p y <;> cases dot j y <;> cases dot h y <;> cases dot h' y <;> cases sh <;>
      cases sh' <;> rfl
  have s0 := hS false false j (fun y => by cases dot j y <;> cases dot h y <;> cases dot h' y <;> rfl)
  have s1 := hS true false (xorVec j h) (fun y => by rw [dot_xor_left]; cases dot j y <;> cases dot h y <;> cases dot h' y <;> rfl)
  have s2 := hS false true (xorVec j h') (fun y => by rw [dot_xor_left]; cases dot j y <;> cases dot h y <;> cases dot h' y <;> rfl)
  have s3 := hS true true (xorVec (xorVec j h) h')
    (fun y => by rw [dot_xor_left, dot_xor_left]; cases dot j y <;> cases dot h y <;> cases dot h' y <;> rfl)
  simp only [sign] at s0 s1 s2 s3
  simp only [Bool.false_eq_true, ↓reduceIte] at s0 s1 s2 s3
  have hXC : ∀ a b, ∃ e, X a b = C a b + 2 * e := by
    intro a b
    refine ⟨sumVecs (fun y => if p y && (dot h y == a) && (dot h' y == b) && dot j y then -1
      else 0), ?_⟩
    simp only [X, C]; rw [← sumVecs_mul_left, ← sumVecs_add]; apply sumVecs_congr; intro y
    cases p y <;> cases dot j y <;> cases dot h y == a <;> cases dot h' y == b <;> rfl
  have t1 : sumVecs (fun y => if p y && dot h y && dot h' y then 1 else 0) = C true true := by
    simp only [C]; apply sumVecs_congr; intro y; cases dot h y <;> cases dot h' y <;> simp
  have t2 : sumVecs (fun y => if p y && dot h y then 1 else 0) = C true false + C true true := by
    simp only [C]; rw [← sumVecs_add]; apply sumVecs_congr; intro y
    cases p y <;> cases dot h y <;> cases dot h' y <;> rfl
  have t3 : sumVecs (fun y => if p y && dot h' y then 1 else 0) = C false true + C true true := by
    simp only [C]; rw [← sumVecs_add]; apply sumVecs_congr; intro y
    cases p y <;> cases dot h y <;> cases dot h' y <;> rfl
  have tw : hammingWeight p = C false false + C false true + C true false + C true true := by
    simp only [C]; rw [← sumVecs_add, ← sumVecs_add, ← sumVecs_add]; unfold hammingWeight
    apply sumVecs_congr; intro y; cases p y <;> cases dot h y <;> cases dot h' y <;> rfl
  have hw : hammingWeight p % 2 ≠ 0 := fun hh => hodd (Int.dvd_of_emod_eq_zero hh)
  rw [t1, t2, t3]
  obtain ⟨a00, ha00⟩ := hXC false false
  obtain ⟨a01, ha01⟩ := hXC false true
  obtain ⟨a10, ha10⟩ := hXC true false
  obtain ⟨a11, ha11⟩ := hXC true true
  rw [tw] at hw
  generalize X false false = x00 at s0 s1 s2 s3 ha00
  generalize X false true = x01 at s0 s1 s2 s3 ha01
  generalize X true false = x10 at s0 s1 s2 s3 ha10
  generalize X true true = x11 at s0 s1 s2 s3 ha11
  generalize C false false = n00 at ha00 hw
  generalize C false true = n01 at ha01 hw ⊢
  generalize C true false = n10 at ha10 hw ⊢
  generalize C true true = n11 at ha11 hw ⊢
  generalize suppSum p j = S0 at s0 h0
  generalize suppSum p (xorVec j h) = S1 at s1 h1
  generalize suppSum p (xorVec j h') = S2 at s2 h2
  generalize suppSum p (xorVec (xorVec j h) h') = S3 at s3 h3
  have hSq : S0 * S0 - S1 * S1 - S2 * S2 + S3 * S3 = 8 * (x00 * x11 + x01 * x10) := by
    rw [s0, s1, s2, s3]; rw [show (8 : Int) = 4 * 2 from rfl]; int_ring
  have hF : F0 - F1 - F2 + F3 = x00 * x11 + x01 * x10 := by omega
  obtain ⟨v, hv⟩ : ∃ v, n00 = 2 * v + 1 - n01 - n10 - n11 := ⟨(n00 + n01 + n10 + n11) / 2, by omega⟩
  have hkey : x00 * x11 + x01 * x10 = n11 + (n10 + n11) * (n01 + n11) +
      2 * (v * n11 - n01 * n11 - n10 * n11 - n11 * n11 + n00 * a11 + a00 * n11 +
        2 * (a00 * a11) + n01 * a10 + a01 * n10 + 2 * (a01 * a10)) := by
    rw [ha00, ha01, ha10, ha11, hv]; int_ring
  omega

/-- Consequence of Theorem 7.2: the energy parity has degree at most two. -/
theorem energy_parity_degree_le_two {k : Nat} (hk : 4 ≤ k) (p : Vec k → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) : DegLe 2 (fun j => energyParity p j) := by
  intro ds hds a
  match ds, hds with
  | [h1, h2, h3], _ =>
    have A := quadratic_energy_parity hk p hodd a h2 h1
    have B := quadratic_energy_parity hk p hodd (xorVec a h3) h2 h1
    show (energyParity p a - energyParity p (xorVec a h1) -
        (energyParity p (xorVec a h2) - energyParity p (xorVec (xorVec a h2) h1)) -
        (energyParity p (xorVec a h3) - energyParity p (xorVec (xorVec a h3) h1) -
          (energyParity p (xorVec (xorVec a h3) h2) -
            energyParity p (xorVec (xorVec (xorVec a h3) h2) h1)))) % 2 = 0
    omega

/-! ### 9.16 The exact defect-moment identity (Theorem 9.1) -/

/-- Energy parity of an integer Walsh value: `((X² - 4)/32) mod 2`. -/
def valParity (X : Int) : Int := ((X * X - 4) / 32) % 2

theorem sumVecs_dvd (m : Int) : {n : Nat} → {f : Vec n → Int} → (∀ x, m ∣ f x) →
    m ∣ sumVecs f
  | 0, _, h => h _
  | _ + 1, _, h => Int.dvd_add (sumVecs_dvd m (fun _ => h _)) (sumVecs_dvd m (fun _ => h _))

theorem valParity_two_mul {x : Int} (hx : x % 2 = 1) :
    ∃ m, valParity (2 * x) = m % 2 ∧ x * x - 1 = 8 * m := by
  obtain ⟨m, hm⟩ := odd_sq_eight hx
  refine ⟨m, ?_, hm⟩
  unfold valParity
  have : 2 * x * (2 * x) - 4 = 32 * m := by
    have h4 : 2 * x * (2 * x) - 4 = 4 * (x * x - 1) := by int_ring
    rw [h4, hm]; omega
  rw [this, Int.mul_ediv_cancel_left _ (by decide)]

theorem key_91 (t v γ μ R ρ : Int) (ht : t % 2 = 1) (hv : v % 2 = 1) :
    (valParity (2 * (t * (v + 2 * γ + 4 * μ) + 2 * (R - 2 * ρ))) +
        valParity (2 * (t * v + 2 * R)) + valParity (2 * (v + 2 * γ + 4 * μ)) +
        valParity (2 * v)) % 2 = (ρ + γ * R) % 2 := by
  obtain ⟨c, hc⟩ : ∃ c, t = 2 * c + 1 := ⟨t / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, v = 2 * w + 1 := ⟨v / 2, by omega⟩
  have o1 : (t * (v + 2 * γ + 4 * μ) + 2 * (R - 2 * ρ)) % 2 = 1 := by
    have : t * (v + 2 * γ + 4 * μ) + 2 * (R - 2 * ρ) =
        2 * (2 * c * (w + γ + 2 * μ) + c + w + γ + 2 * μ + R - 2 * ρ) + 1 := by
      rw [hc, hw]; int_ring
    omega
  have o0 : (t * v + 2 * R) % 2 = 1 := by
    have : t * v + 2 * R = 2 * (2 * c * w + c + w + R) + 1 := by rw [hc, hw]; int_ring
    omega
  have o2 : (v + 2 * γ + 4 * μ) % 2 = 1 := by omega
  obtain ⟨mA1, eA1, sA1⟩ := valParity_two_mul o1
  obtain ⟨mA0, eA0, sA0⟩ := valParity_two_mul o0
  obtain ⟨mV1, eV1, sV1⟩ := valParity_two_mul o2
  obtain ⟨mV0, eV0, sV0⟩ := valParity_two_mul hv
  rw [eA1, eA0, eV1, eV0]
  obtain ⟨T, hT⟩ := odd_sq_eight ht
  obtain ⟨E, hE⟩ := even_mul_pred R
  have hP : (t * t - 1) * (v * v + (v + 2 * γ + 4 * μ) * (v + 2 * γ + 4 * μ)) =
      64 * (T * mV0) + 64 * (T * mV1) + 16 * T := by
    rw [hT, show v * v = 8 * mV0 + 1 by omega,
      show (v + 2 * γ + 4 * μ) * (v + 2 * γ + 4 * μ) = 8 * mV1 + 1 by omega]
    rw [show (64 : Int) = 8 * 8 from rfl, show (16 : Int) = 8 * 2 from rfl]; int_ring
  have big : ((t * (v + 2 * γ + 4 * μ) + 2 * (R - 2 * ρ)) *
        (t * (v + 2 * γ + 4 * μ) + 2 * (R - 2 * ρ)) - 1) +
      ((t * v + 2 * R) * (t * v + 2 * R) - 1) -
      ((v + 2 * γ + 4 * μ) * (v + 2 * γ + 4 * μ) - 1) - (v * v - 1) =
      (t * t - 1) * (v * v + (v + 2 * γ + 4 * μ) * (v + 2 * γ + 4 * μ)) + 8 * (ρ + γ * R) +
        16 * (R - ρ + (2 * c * w + c + w) * R + E - (2 * c * w + c + w) * ρ + c * γ * R -
          t * γ * ρ + t * μ * R - 2 * t * μ * ρ - R * ρ + ρ * ρ) +
        8 * (R * (R - 1) - 2 * E) := by
    rw [hc, hw, show (16 : Int) = 8 * 2 from rfl]; int_ring
  omega

/-- **Theorem 9.1 (exact defect-moment identity)**, on one active flat. Let `p = P_z` be the
    odd-weight local phase on `k ≥ 3` bits with spectrum `V = W_{(-1)^p}`, `r = r_z` the local
    defect lift, `t` odd, and `A = t V + 4 W_r` the local fiber spectrum `A_j(z)` (transport
    identity). For every local frequency direction `e` the slopes
    `L_F = J_F(e) + J_F(0)`, `L_P = J_P(e) + J_P(0)` satisfy
      `L_F + L_P ≡ ∑_y D(y) (e·y + e·c)  (mod 2)`,
    with `D = r mod 2`, `c = ∑_{p(y)=1} y` and `e·c ≡ ∑_y p(y)(e·y)`. Taking `e = e_i` gives the
    vector identity `L_F + L_P = ∑_y D(y)(y + c)` in `F₂^k`. -/
theorem defect_moment_identity {k : Nat} (hk : 3 ≤ k) (p : Vec k → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) (t : Int) (ht : t % 2 = 1) (r : Vec k → Int)
    (e : Vec k) :
    (valParity (t * walshBool p e + 4 * walsh r e) +
        valParity (t * walshBool p zeroVec + 4 * walsh r zeroVec) +
        energyParity p e + energyParity p zeroVec) % 2 =
      (sumVecs (fun y => (if r y % 2 = 1 then 1 else 0) * (if dot e y then 1 else 0)) +
        sumVecs (fun y => if r y % 2 = 1 then (1 : Int) else 0) *
          sumVecs (fun y => if p y && dot e y then 1 else 0)) % 2 := by
  have hQ : (2 : Int) ^ k = 8 * (2 : Int) ^ (k - 3) := by
    rw [show (8 : Int) = 2 ^ 3 from rfl, ← int_pow_add]; congr 1; omega
  have hV0 := walshBool_suppSum p zeroVec
  have hV1 := walshBool_suppSum p e
  simp only [isZeroVec_zero, ↓reduceIte, Int.mul_one] at hV0
  have hS : suppSum p zeroVec - suppSum p e =
      2 * sumVecs (fun y => if p y && dot e y then 1 else 0) := by
    unfold suppSum; rw [← sumVecs_mul_left, ← sumVecs_sub]; apply sumVecs_congr; intro y
    rw [dot_zero_left]; cases p y <;> cases dot e y <;> rfl
  have hR : walsh r e = walsh r zeroVec -
      2 * sumVecs (fun y => r y * (if dot e y then 1 else 0)) := by
    unfold walsh; rw [← sumVecs_mul_left, ← sumVecs_sub]; apply sumVecs_congr; intro y
    rw [dot_zero_left]
    cases dot e y <;> simp only [sign, ↓reduceIte, Bool.false_eq_true] <;> omega
  have hR0 : walsh r zeroVec = sumVecs (fun y => r y * 1) := by
    unfold walsh; apply sumVecs_congr; intro y; rw [dot_zero_left]; rfl
  have hpar : ∀ c : Vec k → Int, (2 : Int) ∣ sumVecs (fun y => r y * c y) -
      sumVecs (fun y => (if r y % 2 = 1 then 1 else 0) * c y) := by
    intro c; rw [← sumVecs_sub]; apply sumVecs_dvd; intro y
    have : (2 : Int) ∣ r y - (if r y % 2 = 1 then 1 else 0) := by
      split <;> exact Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨u, hu⟩ := this
    exact ⟨u * c y, by rw [← Int.sub_mul, hu, Int.mul_assoc]⟩
  have p1 := hpar (fun y => if dot e y then 1 else 0)
  have p2 := hpar (fun _ => 1)
  have hD1 : sumVecs (fun y => (if r y % 2 = 1 then (1 : Int) else 0) * 1) =
      sumVecs (fun y => if r y % 2 = 1 then (1 : Int) else 0) :=
    sumVecs_congr (fun y => Int.mul_one _)
  have hS0 := suppSum_odd p hodd zeroVec
  have hS1 : suppSum p e = suppSum p zeroVec -
      2 * sumVecs (fun y => if p y && dot e y then 1 else 0) := by omega
  rw [hS1, hQ] at hV1
  rw [hQ] at hV0
  rw [show energyParity p e = valParity (walshBool p e) from rfl,
    show energyParity p zeroVec = valParity (walshBool p zeroVec) from rfl, hV1, hR, hV0]
  rw [← hR0] at p2
  rw [hD1] at p2
  generalize (2 : Int) ^ (k - 3) = Q
  generalize suppSum p zeroVec = S0 at hS0 ⊢
  generalize sumVecs (fun y => if p y && dot e y then 1 else 0) = γ
  generalize (if isZeroVec e then (1 : Int) else 0) = dl
  generalize walsh r zeroVec = R at p2 ⊢
  generalize sumVecs (fun y => r y * (if dot e y then 1 else 0)) = ρ at p1 ⊢
  generalize sumVecs (fun y => (if r y % 2 = 1 then 1 else 0) * (if dot e y then 1 else 0)) =
    ρ' at p1 ⊢
  generalize sumVecs (fun y => if r y % 2 = 1 then (1 : Int) else 0) = R' at p2 ⊢
  have key := key_91 t (4 * Q - S0) γ (Q * (dl - 1)) R ρ ht (by omega)
  have a1 : t * (8 * Q * dl - 2 * (S0 - 2 * γ)) + 4 * (R - 2 * ρ) =
      2 * (t * (4 * Q - S0 + 2 * γ + 4 * (Q * (dl - 1))) + 2 * (R - 2 * ρ)) := by int_ring
  have a0 : t * (8 * Q - 2 * S0) + 4 * R = 2 * (t * (4 * Q - S0) + 2 * R) := by int_ring
  have b1 : 8 * Q * dl - 2 * (S0 - 2 * γ) = 2 * (4 * Q - S0 + 2 * γ + 4 * (Q * (dl - 1))) := by
    int_ring
  have b0 : 8 * Q - 2 * S0 = 2 * (4 * Q - S0) := by int_ring
  rw [a1, a0, b1, b0, key]
  obtain ⟨u, hu⟩ := p2
  have : γ * R = R' * γ + 2 * (γ * u) := by
    rw [show R = R' + 2 * u by omega]; int_ring
  omega

/-! ### 9.17 Dual inspectors (Corollary 9.2) -/

/-- Walsh transform on `F₂^k × F₂^d` (coordinates adapted to `H ⊕ K`):
    `W(y, z) = ∑_{u,v} g(u,v) (-1)^{y·u + z·v}`. -/
def walsh2 {k d : Nat} (g : Vec k → Vec d → Int) (y : Vec k) (z : Vec d) : Int :=
  walsh (fun v => walsh (fun u => g u v) y) z

/-- Fiber transport: `∑_y W(y,z) (-1)^{j·y} = 2^k W_{g(j,·)}(z)`. -/
theorem walsh2_fiber {k d : Nat} (g : Vec k → Vec d → Int) (j : Vec k) (z : Vec d) :
    sumVecs (fun y => walsh2 g y z * sign (dot j y)) = (2 : Int) ^ k * walsh (g j) z := by
  unfold walsh2
  have e1 : ∀ y, walsh (fun v => walsh (fun u => g u v) y) z * sign (dot j y) =
      sumVecs (fun v => walsh (fun u => g u v) y * sign (dot j y) * sign (dot z v)) := by
    intro y; unfold walsh; rw [← sumVecs_mul_right]; apply sumVecs_congr; intro v; int_ring
  rw [sumVecs_congr e1, sumVecs_swap]
  have e2 : ∀ v, sumVecs (fun y => walsh (fun u => g u v) y * sign (dot j y) * sign (dot z v)) =
      (2 : Int) ^ k * (g j v * sign (dot z v)) := by
    intro v
    rw [sumVecs_mul_right]
    show walsh (walsh (fun u => g u v)) j * sign (dot z v) = _
    rw [walsh_walsh]; int_ring
  rw [sumVecs_congr e2]
  unfold walsh; rw [← sumVecs_mul_left]

theorem degLe_add {n r : Nat} {f g : Vec n → Int} (hf : DegLe r f) (hg : DegLe r g) :
    DegLe r (fun x => f x + g x) := by
  intro ds hds a; rw [diffs_add']; have := hf ds hds a; have := hg ds hds a; omega

/-- **Corollary 9.2 (dual inspectors).** Let `F` be a Boolean function on `F₂^k × F₂^d`
    (`k ≥ 3` local, `d ≥ 4` transverse coordinates) whose spectrum is `W = 2^k (t (-1)^P + 4r)`,
    `t` odd, with every local phase `P_z = P(·, z)` of odd weight. For every inspector
    `λ ∈ RM(d - 3, d)` and local direction `e`,
      `∑_z λ(z) L_P(z) ≡ ∑_{z,y} λ(z) D(y,z) (e·y + e·c(z))  (mod 2)`,
    `L_P(z) = J_P(z, e) + J_P(z, 0)`, `D = r mod 2`, `e·c(z) ≡ ∑_y P(y,z)(e·y)`. -/
theorem dual_inspectors {k d : Nat} (hk : 3 ≤ k) (hd : 4 ≤ d) (F : Vec k → Vec d → Bool)
    (P : Vec k → Vec d → Bool) (r : Vec k → Vec d → Int) (t : Int) (ht : t % 2 = 1)
    (hX : ∀ y z, walsh2 (fun u v => sign (F u v)) y z =
      (2 : Int) ^ k * (t * sign (P y z) + 4 * r y z))
    (hP : ∀ z, ¬ (2 : Int) ∣ hammingWeight (fun y => P y z))
    (lam : Vec d → Int) (hlam : DegLe (d - 3) lam) (e : Vec k) :
    sumVecs (fun z => lam z * (energyParity (fun y => P y z) e +
        energyParity (fun y => P y z) zeroVec)) % 2 =
      sumVecs (fun z => lam z *
        (sumVecs (fun y => (if r y z % 2 = 1 then 1 else 0) * (if dot e y then 1 else 0)) +
          sumVecs (fun y => if r y z % 2 = 1 then (1 : Int) else 0) *
            sumVecs (fun y => if P y z && dot e y then 1 else 0))) % 2 := by
  -- fiber identity `W_{F(j,·)}(z) = t V_z(j) + 4 R_z(j)`
  have hfib : ∀ j z, walshBool (F j) z =
      t * walshBool (fun y => P y z) j + 4 * walsh (fun y => r y z) j := by
    intro j z
    have h1 := walsh2_fiber (fun u v => sign (F u v)) j z
    have h2 : sumVecs (fun y => walsh2 (fun u v => sign (F u v)) y z * sign (dot j y)) =
        (2 : Int) ^ k * (t * walshBool (fun y => P y z) j + 4 * walsh (fun y => r y z) j) := by
      rw [sumVecs_congr (fun y => by rw [hX y z])]
      unfold walshBool walsh
      rw [← sumVecs_mul_left, ← sumVecs_mul_left, ← sumVecs_add, ← sumVecs_mul_left]
      apply sumVecs_congr; intro y; int_ring
    rw [h1] at h2
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos k)) h2
  -- each input fiber has odd weight
  have hFodd : ∀ j, ¬ (2 : Int) ∣ hammingWeight (F j) := by
    intro j hj
    have h4 := (walshBool_dvd_four_iff_even_wt (by omega) (F j) zeroVec).mpr hj
    rw [hfib] at h4
    have hV := ((local_energy_quantized hk (fun y => P y zeroVec) (hP zeroVec)).1 j).1
    obtain ⟨c, hc⟩ := h4
    obtain ⟨c', hc'⟩ : ∃ c', t = 2 * c' + 1 := ⟨t / 2, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, walshBool (fun y => P y zeroVec) j = 4 * q + 2 := ⟨walshBool (fun y => P y zeroVec) j / 4, by omega⟩
    rw [hq, hc'] at hc
    have : (2 * c' + 1) * (4 * q + 2) = 4 * (2 * c' * q + c' + q) + 2 := by int_ring
    omega
  -- the transverse slope field `L_F` is quadratic
  have hLF : DegLe 2 (fun z => energyParity (F e) z + energyParity (F zeroVec) z) :=
    degLe_add (energy_parity_degree_le_two hd (F e) (hFodd e))
      (energy_parity_degree_le_two hd (F zeroVec) (hFodd zeroVec))
  have hsum := sum_even_of_degLe (r := d - 3 + 2) (by omega) _ (degLe_mul hlam hLF)
  -- pointwise Theorem 9.1
  have hpt : ∀ z, (2 : Int) ∣ (energyParity (F e) z + energyParity (F zeroVec) z) +
      (energyParity (fun y => P y z) e + energyParity (fun y => P y z) zeroVec) -
      (sumVecs (fun y => (if r y z % 2 = 1 then 1 else 0) * (if dot e y then 1 else 0)) +
        sumVecs (fun y => if r y z % 2 = 1 then (1 : Int) else 0) *
          sumVecs (fun y => if P y z && dot e y then 1 else 0)) := by
    intro z
    have h := defect_moment_identity hk (fun y => P y z) (hP z) t ht (fun y => r y z) e
    rw [← hfib, ← hfib] at h
    rw [show energyParity (F e) z = valParity (walshBool (F e) z) from rfl,
      show energyParity (F zeroVec) z = valParity (walshBool (F zeroVec) z) from rfl]
    exact Int.dvd_of_emod_eq_zero (by omega)
  have hall := sumVecs_dvd 2 (fun z => Int.dvd_trans (hpt z) (Int.dvd_mul_right _ (lam z)))
  have e1 : sumVecs (fun z => ((energyParity (F e) z + energyParity (F zeroVec) z) +
      (energyParity (fun y => P y z) e + energyParity (fun y => P y z) zeroVec) -
      (sumVecs (fun y => (if r y z % 2 = 1 then 1 else 0) * (if dot e y then 1 else 0)) +
        sumVecs (fun y => if r y z % 2 = 1 then (1 : Int) else 0) *
          sumVecs (fun y => if P y z && dot e y then 1 else 0))) * lam z) =
      sumVecs (fun z => lam z * (energyParity (F e) z + energyParity (F zeroVec) z)) +
      sumVecs (fun z => lam z * (energyParity (fun y => P y z) e +
        energyParity (fun y => P y z) zeroVec)) -
      sumVecs (fun z => lam z *
        (sumVecs (fun y => (if r y z % 2 = 1 then 1 else 0) * (if dot e y then 1 else 0)) +
          sumVecs (fun y => if r y z % 2 = 1 then (1 : Int) else 0) *
            sumVecs (fun y => if P y z && dot e y then 1 else 0))) := by
    rw [← sumVecs_add, ← sumVecs_sub]; apply sumVecs_congr; intro z; int_ring
  rw [e1] at hall
  have hsum' : sumVecs (fun z => lam z * (energyParity (F e) z + energyParity (F zeroVec) z)) % 2
      = 0 := hsum
  omega

/-! ### 9.18 Joint repair cost (Theorem 9.3) -/

theorem degLe_congr {n r : Nat} {f g : Vec n → Int} (hfg : ∀ x, (f x - g x) % 2 = 0)
    (hf : DegLe r f) : DegLe r g := by
  intro ds hds a
  have h1 := hf ds hds a
  have h2 := diffs_dvd_of_pointwise_dvd ds (fun x => Int.dvd_of_emod_eq_zero (hfg x)) a
  rw [diffs_sub] at h2
  omega

theorem degLe_zero_fn {n r : Nat} : DegLe r (fun _ : Vec n => (0 : Int)) := by
  intro ds hds a
  rw [diffs_const ds (by intro h; simp [h] at hds) 0 a]; rfl

theorem degLe_mono {n r s : Nat} {f : Vec n → Int} (h : DegLe r f) (hrs : r ≤ s) :
    DegLe s f := degLe_of_degLt (degLt_mono (degLt_of_degLe h) (by omega))

theorem degLe_xor {n r : Nat} {u v : Vec n → Bool}
    (hu : DegLe r (fun x => if u x then 1 else 0)) (hv : DegLe r (fun x => if v x then 1 else 0)) :
    DegLe r (fun x => if xor (u x) (v x) then 1 else 0) :=
  degLe_congr (fun x => by cases u x <;> cases v x <;> decide) (degLe_add hu hv)

theorem degLe_dot {d e : Nat} : {r : Nat} → (c : Vec r) → (L : Vec d → Vec r) →
    (∀ i, DegLe e (fun z => if L z i then 1 else 0)) →
    DegLe e (fun z => if dot c (L z) then 1 else 0)
  | 0, _, _, _ => by
    have : ∀ z : Vec d, (if dot (fun i : Fin 0 => Fin.elim0 i) (fun i : Fin 0 => Fin.elim0 i)
      then (1 : Int) else 0) = 0 := fun _ => rfl
    exact degLe_zero_fn
  | r + 1, c, L, hL => by
    show DegLe e (fun z => if xor (c ⟨0, Nat.zero_lt_succ _⟩ && L z ⟨0, Nat.zero_lt_succ _⟩)
      (dot (tailVec c) (tailVec (L z))) then 1 else 0)
    apply degLe_xor
    · cases c ⟨0, Nat.zero_lt_succ _⟩
      · exact degLe_congr (fun _ => rfl) (degLe_zero_fn (r := e))
      · exact hL ⟨0, Nat.zero_lt_succ _⟩
    · exact degLe_dot (tailVec c) (fun z => tailVec (L z))
        (fun i => hL ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- **Theorem 9.3 (joint repair cost), counting form.** Let `L_P, L_F : F₂^d → F₂^r` be slope
    fields whose `L_F` components are quadratic and whose `L_P` components are linearly
    independent modulo `RM(2, d)` with every nonzero combination of degree at most `D ≥ 2`. Then
      `#{z : L_P(z) ≠ L_F(z)} / 2^d ≥ 2^{1-D} (1 - 2^{-r})`,
    cleared: `2 (2^r - 1) 2^d ≤ 2^r 2^D #{z : L_P(z) ≠ L_F(z)}`. -/
theorem joint_repair_cost {d r D : Nat} (hD : 2 ≤ D) (Lp Lf : Vec d → Vec r)
    (hLf : ∀ i, DegLe 2 (fun z => if Lf z i then 1 else 0))
    (hLp : ∀ c : Vec r, c ≠ zeroVec →
      DegLe D (fun z => if dot c (Lp z) then 1 else 0) ∧
        ¬ DegLe 2 (fun z => if dot c (Lp z) then 1 else 0)) :
    2 * (((2 : Int) ^ r - 1) * (2 : Int) ^ d) ≤
      (2 : Int) ^ r * (2 : Int) ^ D *
        sumVecs (fun z => if isZeroVec (xorVec (Lp z) (Lf z)) then 0 else 1) := by
  let g : Vec r → Vec d → Int := fun c z => if dot c (xorVec (Lp z) (Lf z)) then 1 else 0
  -- every nonzero combination of the discrepancy is a nonzero word of degree ≤ D
  have hbound : ∀ c : Vec r, (if isZeroVec c then 0 else (2 : Int) ^ d) ≤
      (2 : Int) ^ D * oddCount (g c) := by
    intro c
    have hoc : 0 ≤ oddCount (g c) := by
      have := sumVecs_mono (fun z => show (0 : Int) ≤ if g c z % 2 = 1 then 1 else 0 by split <;> omega)
      rw [sumVecs_const, Int.mul_zero] at this; exact this
    have hpos := two_pow_pos D
    by_cases hc : isZeroVec c = true
    · rw [if_pos hc]; exact Int.mul_nonneg (by omega) hoc
    · rw [if_neg hc]
      have hne : c ≠ zeroVec := fun h => hc ((isZeroVec_true_iff c).mpr h)
      obtain ⟨hdeg, hnot⟩ := hLp c hne
      have hfC : DegLe 2 (fun z => if dot c (Lf z) then 1 else 0) := degLe_dot c Lf hLf
      have hgx : ∀ z, g c z = if xor (dot c (Lp z)) (dot c (Lf z)) then 1 else 0 := by
        intro z; simp only [g]; rw [dot_xor_right]
      have hgdeg : DegLe D (g c) :=
        degLe_congr (fun z => by rw [hgx, Int.sub_self]; rfl) (degLe_xor hdeg (degLe_mono hfC hD))
      have hodd : ∃ z, g c z % 2 = 1 := by
        apply Classical.byContradiction; intro hno
        apply hnot
        refine degLe_congr (fun z => ?_) hfC
        have : ¬ g c z % 2 = 1 := fun h => hno ⟨z, h⟩
        rw [hgx] at this
        revert this
        cases dot c (Lp z) <;> cases dot c (Lf z) <;> decide
      exact rm_min_distance D (g c) (fun ds hds a => hgdeg ds hds a) hodd
  -- character count: `2 ∑_c [c·u = 1] = 2^r [u ≠ 0]`
  have hchar : ∀ z, 2 * sumVecs (fun c => g c z) =
      (2 : Int) ^ r * (if isZeroVec (xorVec (Lp z) (Lf z)) then 0 else 1) := by
    intro z
    have hs := sum_sign_dot_left (xorVec (Lp z) (Lf z))
    have e : ∀ c, 2 * g c z = 1 - sign (dot c (xorVec (Lp z) (Lf z))) := by
      intro c; simp only [g]; cases dot c (xorVec (Lp z) (Lf z)) <;> rfl
    rw [← sumVecs_mul_left, sumVecs_congr e, sumVecs_sub, hs, sumVecs_const]
    split <;> simp
  have hoc : ∀ c, oddCount (g c) = sumVecs (fun z => g c z) := by
    intro c; unfold oddCount; apply sumVecs_congr; intro z; simp only [g]; split <;> simp
  have hsum := sumVecs_mono hbound
  have hL : sumVecs (fun c : Vec r => if isZeroVec c then (0 : Int) else (2 : Int) ^ d) =
      ((2 : Int) ^ r - 1) * (2 : Int) ^ d := by
    have e : ∀ c : Vec r, (if isZeroVec c then (0 : Int) else (2 : Int) ^ d) =
        (2 : Int) ^ d - (if isZeroVec c then (2 : Int) ^ d else 0) := by
      intro c; split <;> simp
    rw [sumVecs_congr e, sumVecs_sub, sumVecs_const, sumVecs_delta_zero]; int_ring
  have hR : sumVecs (fun c => (2 : Int) ^ D * oddCount (g c)) * 2 =
      (2 : Int) ^ r * (2 : Int) ^ D *
        sumVecs (fun z => if isZeroVec (xorVec (Lp z) (Lf z)) then 0 else 1) := by
    rw [sumVecs_mul_left, sumVecs_congr hoc, sumVecs_swap, Int.mul_assoc, Int.mul_comm _ 2,
      ← sumVecs_mul_left, sumVecs_congr hchar, sumVecs_mul_left]
    int_ring
  rw [hL] at hsum
  rw [← hR]
  omega

/-! ### 9.19 The defect budget (9.1) and the average-rank energy bound (10.1) -/

/-- Pointwise deficit of an aligned value `W τ = B - 4 s j`: `B² - W² = 8 s j (B - 2 s j)`, which
    is `≥ 0`, `≥ c₀ = 4s(B-s)` when `j ≠ 0`, and `≥ c₁ = 8s(B-2s)` when `t ≡ 1 (mod 4)` and `j`
    is odd. -/
theorem aligned_deficit {s B t W τ : Int} (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1) (hc : -B ≤ W ∧ W ≤ B) (hτ : τ = 1 ∨ τ = -1)
    (hcong : (B - W * τ) % (4 * s) = 0) :
    0 ≤ B * B - W * W ∧
    ((B - W * τ) / (4 * s) ≠ 0 → 4 * s * (B - s) ≤ B * B - W * W) ∧
    (t % 4 = 1 → ((B - W * τ) / (4 * s)) % 2 = 1 → 8 * s * (B - 2 * s) ≤ B * B - W * W) := by
  obtain ⟨hj0, hj1⟩ := aligned_j_bounds hs hB ht hc hτ hcong
  have ed := Int.emod_add_ediv (B - W * τ) (4 * s)
  rw [hcong, Int.zero_add] at ed
  generalize (B - W * τ) / (4 * s) = j at hj0 hj1 ed ⊢
  have hWW : W * W = (W * τ) * (W * τ) := by rcases hτ with rfl | rfl <;> int_ring
  have hWτ : W * τ = B - 4 * s * j := by omega
  have hdef : B * B - W * W = 4 * (2 * s * j) * (B - 2 * s * j) := by rw [hWW, hWτ]; int_ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdef]
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) hj0)) (by omega)
  · intro hj
    have hx1 : s ≤ 2 * s * j := by
      have : 1 ≤ j := by omega
      have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ 2 * s by omega); omega
    have key : 4 * (2 * s * j) * (B - 2 * s * j) - 4 * s * (B - s) =
        4 * ((2 * s * j - s) * (B - s - 2 * s * j)) := by int_ring
    have := Int.mul_nonneg (show (0 : Int) ≤ 2 * s * j - s by omega)
      (show (0 : Int) ≤ B - s - 2 * s * j by omega)
    rw [hdef]; omega
  · intro ht4 hjodd
    obtain ⟨c, hc4⟩ : ∃ c, t = 4 * c + 1 := ⟨t / 4, by omega⟩
    have hj2c : j ≤ 2 * c := by
      have h1 : (2 * s) * j ≤ (2 * s) * (2 * c) := by
        have : B - s = (2 * s) * (2 * c) := by rw [hB, hc4]; int_ring
        have : (2 * s) * j = 2 * s * j := rfl
        omega
      exact Int.le_of_mul_le_mul_left h1 (by omega)
    have hx1 : 2 * s ≤ 2 * s * j := by
      have : 1 ≤ j := by omega
      have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ 2 * s by omega); omega
    have hx2 : 2 * s * j ≤ B - 3 * s := by
      have : j ≤ 2 * c - 1 := by omega
      have h := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ 2 * s by omega)
      have : 2 * s * (2 * c - 1) = B - 3 * s := by rw [hB, hc4]; int_ring
      omega
    have key : 4 * (2 * s * j) * (B - 2 * s * j) - 8 * s * (B - 2 * s) =
        4 * ((2 * s * j - 2 * s) * (B - 2 * s - 2 * s * j)) := by int_ring
    have := Int.mul_nonneg (show (0 : Int) ≤ 2 * s * j - 2 * s by omega)
      (show (0 : Int) ≤ B - 2 * s - 2 * s * j by omega)
    rw [hdef]; omega

/-- **The defect budget (9.1).** For odd-integer-valued `g` with `|W| ≤ B = s t` (`t` odd) and a
    phase sign `τ` with `W τ ≡ B (mod 4s)`, write `W τ = B - 4 s j`. With `E = B² - N`,
      `c₀ |supp r| ≤ N E`,  `c₀ = 4s(B - s)`,  `supp r = {j ≠ 0}`,
    and if `t ≡ 1 (mod 4)`,
      `c₁ |supp D| ≤ N E`,  `c₁ = 8s(B - 2s)`,  `supp D = {j odd}`. -/
theorem defect_budget {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1) (τ : Vec n → Int)
    (hτ : ∀ a, τ a = 1 ∨ τ a = -1) (s B t : Int) (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1) (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B)
    (hcong : ∀ a, (B - walsh g a * τ a) % (4 * s) = 0) :
    4 * s * (B - s) * sumVecs (fun a => if (B - walsh g a * τ a) / (4 * s) = 0 then 0 else 1) ≤
      (2 : Int) ^ n * (B * B - (2 : Int) ^ n) ∧
    (t % 4 = 1 → 8 * s * (B - 2 * s) *
      sumVecs (fun a => if ((B - walsh g a * τ a) / (4 * s)) % 2 = 1 then 1 else 0) ≤
        (2 : Int) ^ n * (B * B - (2 : Int) ^ n)) := by
  have hpt := fun a => aligned_deficit hs hB ht (hcap a) (hτ a) (hcong a)
  have hpar := parseval_floor_odd g hodd
  rw [two_sq_pow] at hpar
  have htot : sumVecs (fun a => B * B - walsh g a * walsh g a) ≤
      (2 : Int) ^ n * (B * B - (2 : Int) ^ n) := by
    rw [sumVecs_sub, sumVecs_const]
    have : (2 : Int) ^ n * (B * B - (2 : Int) ^ n) =
        (2 : Int) ^ n * (B * B) - (2 : Int) ^ n * (2 : Int) ^ n := by int_ring
    omega
  constructor
  · rw [← sumVecs_mul_left]
    refine Int.le_trans (sumVecs_mono (fun a => ?_)) htot
    obtain ⟨h0, h1, _⟩ := hpt a
    split
    · rw [Int.mul_zero]; exact h0
    · rw [Int.mul_one]; exact h1 (by assumption)
  · intro ht4
    rw [← sumVecs_mul_left]
    refine Int.le_trans (sumVecs_mono (fun a => ?_)) htot
    obtain ⟨h0, _, h2⟩ := hpt a
    split
    · rw [Int.mul_one]; exact h2 ht4 (by assumption)
    · rw [Int.mul_zero]; exact h0

/-- **Energy obstruction (10.1)** from a defect count. If a rank argument gives
    `|supp D| ≥ N b / (16 s)` with `b ≥ 0`, then `E ≥ b (B - s)/4`, and `E ≥ b (B - 2s)/2` when
    `t ≡ 1 (mod 4)`. -/
theorem energy_from_defect_count {n : Nat} (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1)
    (τ : Vec n → Int) (hτ : ∀ a, τ a = 1 ∨ τ a = -1) (s B t b : Int) (hs : 0 < s)
    (hB : B = s * t) (ht : t % 2 = 1) (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B)
    (hcong : ∀ a, (B - walsh g a * τ a) % (4 * s) = 0) (hb0 : 0 ≤ b)
    (hb : (2 : Int) ^ n * b ≤
      16 * s * sumVecs (fun a => if ((B - walsh g a * τ a) / (4 * s)) % 2 = 1 then 1 else 0)) :
    b * (B - s) ≤ 4 * (B * B - (2 : Int) ^ n) ∧
    (t % 4 = 1 → b * (B - 2 * s) ≤ 2 * (B * B - (2 : Int) ^ n)) := by
  obtain ⟨h0, h1⟩ := defect_budget g hodd τ hτ s B t hs hB ht hcap hcong
  have hN := two_pow_pos n
  have hsB : s ≤ B := by
    have h0 := hcap zeroVec
    have ht1 : 1 ≤ t := by
      apply Classical.byContradiction; intro hn
      have : s * t ≤ s * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    have := Int.mul_le_mul_of_nonneg_left ht1 (show (0 : Int) ≤ s by omega)
    omega
  have hE : 0 ≤ (2 : Int) ^ n * (B * B - (2 : Int) ^ n) := by
    have := Int.le_trans (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega))
      (show (0 : Int) ≤ sumVecs (fun a => if (B - walsh g a * τ a) / (4 * s) = 0 then 0 else 1)
        by have := sumVecs_mono (fun a => show (0 : Int) ≤
              if (B - walsh g a * τ a) / (4 * s) = 0 then 0 else 1 by split <;> omega)
           rw [sumVecs_const, Int.mul_zero] at this; exact this)) h0
    exact this
  have hEn : 0 ≤ B * B - (2 : Int) ^ n := by
    apply Classical.byContradiction; intro hneg
    have := Int.mul_lt_mul_of_pos_left (show B * B - (2 : Int) ^ n < 0 by omega) hN
    omega
  have hle : sumVecs (fun a => if ((B - walsh g a * τ a) / (4 * s)) % 2 = 1 then (1 : Int) else 0) ≤
      sumVecs (fun a => if (B - walsh g a * τ a) / (4 * s) = 0 then 0 else 1) :=
    sumVecs_mono (fun a => by split <;> split <;> omega)
  generalize sumVecs (fun a => if ((B - walsh g a * τ a) / (4 * s)) % 2 = 1 then (1 : Int) else 0)
    = D at hb hle h1
  generalize sumVecs (fun a => if (B - walsh g a * τ a) / (4 * s) = 0 then (0 : Int) else 1)
    = R at h0 hle
  generalize (2 : Int) ^ n = N at hN hb h0 h1 hE hEn ⊢
  generalize B * B - N = E at h0 h1 hE hEn ⊢
  constructor
  · -- N b (B - s) ≤ 16 s D (B - s) ≤ 16 s R (B - s) = 4 c₀ R ≤ 4 N E
    have k1 := Int.mul_le_mul_of_nonneg_right hb (show (0 : Int) ≤ B - s by omega)
    have k2 := Int.mul_le_mul_of_nonneg_left hle
      (show (0 : Int) ≤ 16 * s * (B - s) by
        exact Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega))
    have e1 : 16 * s * D * (B - s) = 16 * s * (B - s) * D := by int_ring
    have e2 : 16 * s * (B - s) * R = 4 * (4 * s * (B - s) * R) := by int_ring
    have : N * (b * (B - s)) ≤ N * (4 * E) := by
      have e3 : N * b * (B - s) = N * (b * (B - s)) := by int_ring
      have e4 : N * (4 * E) = 4 * (N * E) := by int_ring
      omega
    exact Int.le_of_mul_le_mul_left this hN
  · intro ht4
    have hc := h1 ht4
    by_cases hB2 : 0 ≤ B - 2 * s
    · have k1 := Int.mul_le_mul_of_nonneg_right hb hB2
      have e1 : 16 * s * D * (B - 2 * s) = 2 * (8 * s * (B - 2 * s) * D) := by int_ring
      have : N * (b * (B - 2 * s)) ≤ N * (2 * E) := by
        have e3 : N * b * (B - 2 * s) = N * (b * (B - 2 * s)) := by int_ring
        have e4 : N * (2 * E) = 2 * (N * E) := by int_ring
        omega
      exact Int.le_of_mul_le_mul_left this hN
    · have : b * (B - 2 * s) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos hb0 (by omega)
      omega

/-! ### 9.20 The higher-order dual moment identity (Theorem 10.2) -/

theorem diffs_pullback {n d : Nat} (lin : Vec d → Vec n)
    (hlin : ∀ x y, lin (xorVec x y) = xorVec (lin x) (lin y)) (a0 : Vec n) :
    (ds : List (Vec d)) → (G : Vec n → Int) → ∀ x,
    diffs ds (fun x => G (xorVec a0 (lin x))) x = diffs (ds.map lin) G (xorVec a0 (lin x))
  | [], _, _ => rfl
  | e :: ds, G, x => by
    show diffs ds (diff e (fun x => G (xorVec a0 (lin x)))) x =
      diffs (ds.map lin) (diff (lin e) G) (xorVec a0 (lin x))
    rw [← diffs_pullback lin hlin a0 ds (diff (lin e) G) x]
    apply diffs_congr; intro y
    simp only [diff]; rw [hlin, xorVec_assoc]

/-- Pulling back along an affine map `x ↦ a0 + lin(x)` does not raise the degree. -/
theorem degLe_pullback {n d r : Nat} (lin : Vec d → Vec n)
    (hlin : ∀ x y, lin (xorVec x y) = xorVec (lin x) (lin y)) (a0 : Vec n) (G : Vec n → Int)
    (hG : DegLe r G) : DegLe r (fun x => G (xorVec a0 (lin x))) := by
  intro ds hds x
  rw [diffs_pullback lin hlin a0 ds G x]
  exact hG _ (by simp [hds]) _

/-- A monomial `x^S` has degree `|S|`. -/
theorem degLe_monomial {n : Nat} (S : Vec n) : DegLe (wt S) (fun x => if subB S x then 1 else 0) := by
  intro ds hds a
  have h := monomial_diffs_dvd S ds (by omega) a
  rw [show ds.length - wt S = 1 by omega] at h
  exact Int.emod_eq_zero_of_dvd h

/-- **Theorem 10.2 (higher-order dual moment identity), entrywise.** In the setting of
    Theorem 10.1 (`W_g = 2^k (t (-1)^L + 4r)`, `L` a lift whose `(k+2)`-fold differences are
    divisible by 4), let `A = {a0 + lin(x) : x ∈ F₂^d}` be an affine flat with local
    coordinates `x` and `d ≥ k + 2 + 2ℓ`. For monomials `x^S`, `x^{S'}` of degree `≤ ℓ`,
      `∑_{x} C(a0 + lin x) x^S x^{S'} ≡ ∑_{x} r(a0 + lin x) x^S x^{S'}  (mod 2)`,
    `C = L(L-1)/2 ≡ C_P` the carry polynomial and `r ≡ D`. This is `M_A^{(ℓ)} = ∑ C_P v vᵀ
    = ∑ D v vᵀ` over `F₂`. -/
theorem higher_moment_identity {n k d l : Nat} (hkn : k + 3 ≤ n) (hd : k + 2 + 2 * l ≤ d)
    (g : Vec n → Int) (hodd : ∀ x, g x % 2 = 1) (t : Int) (ht : t % 2 = 1) (L r : Vec n → Int)
    (hL : ∀ ds : List (Vec n), ds.length = k + 2 → ∀ a, (4 : Int) ∣ diffs ds L a)
    (hX : ∀ a, walsh g a = (2 : Int) ^ k * (t * parSign (L a) + 4 * r a))
    (lin : Vec d → Vec n) (hlin : ∀ x y, lin (xorVec x y) = xorVec (lin x) (lin y)) (a0 : Vec n)
    (S S' : Vec d) (hS : wt S ≤ l) (hS' : wt S' ≤ l) :
    sumVecs (fun x => L (xorVec a0 (lin x)) * (L (xorVec a0 (lin x)) - 1) / 2 *
        (if subB S x then 1 else 0) * (if subB S' x then 1 else 0)) % 2 =
      sumVecs (fun x => r (xorVec a0 (lin x)) *
        (if subB S x then 1 else 0) * (if subB S' x then 1 else 0)) % 2 := by
  have hG : DegLe (k + 1) (fun x => r x + L x * (L x - 1) / 2) :=
    fun ds hds a => defect_carry_coset hkn g hodd t ht L r hL hX ds hds a
  have h1 := degLe_pullback lin hlin a0 _ hG
  have h2 := degLe_mul (degLe_mul h1 (degLe_mono (degLe_monomial S) hS))
    (degLe_mono (degLe_monomial S') hS')
  have hsum := sum_even_of_degLe (r := k + 1 + l + l) (by omega) _ h2
  have e : sumVecs (fun x => (r (xorVec a0 (lin x)) +
      L (xorVec a0 (lin x)) * (L (xorVec a0 (lin x)) - 1) / 2) *
        (if subB S x then 1 else 0) * (if subB S' x then 1 else 0)) =
      sumVecs (fun x => r (xorVec a0 (lin x)) *
        (if subB S x then 1 else 0) * (if subB S' x then 1 else 0)) +
      sumVecs (fun x => L (xorVec a0 (lin x)) * (L (xorVec a0 (lin x)) - 1) / 2 *
        (if subB S x then 1 else 0) * (if subB S' x then 1 else 0)) := by
    rw [← sumVecs_add]; apply sumVecs_congr; intro x; int_ring
  rw [e] at hsum
  omega

/-! ### 9.21 Forced plane patterns (Theorem 6.2, second part) -/

theorem neg_iabs_le_mul (c R X : Int) (hc : c = 1 ∨ c = -1) (hX : 0 ≤ X) :
    -(X * iabs R) ≤ X * (c * R) := by
  have h : -iabs R ≤ c * R := by unfold iabs; rcases hc with rfl | rfl <;> split <;> omega
  have := Int.mul_le_mul_of_nonneg_left h hX
  rw [Int.mul_neg] at this; exact this

theorem xor4_cong (b1 b2 b3 b4 : Bool) (p1 p2 p3 p4 : Int)
    (c1 : ((if b1 then 1 else 0) - p1) % 2 = 0) (c2 : ((if b2 then 1 else 0) - p2) % 2 = 0)
    (c3 : ((if b3 then 1 else 0) - p3) % 2 = 0) (c4 : ((if b4 then 1 else 0) - p4) % 2 = 0) :
    (1 + (p1 - p2 - (p3 - p4)) - (if xor (xor b1 b2) (xor b3 b4) then 0 else 1)) % 2 = 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp at c1 c2 c3 c4 ⊢ <;> omega

/-- If `P ≡ P_ℓ (mod 2)` with `deg P_ℓ ≤ r + 2` and `ℓ = Δ_hΔ_j P` is not identically one, the
    zero locus of `ℓ` has mass at least `N / 2^r` (Lemma 1.3 distance). -/
theorem zero_plane_bound {n r : Nat} (P : Vec n → Bool) (Pl : Vec n → Int)
    (hPl : DegLe (r + 2) Pl) (hcong : ∀ a, ((if P a then 1 else 0) - Pl a) % 2 = 0)
    (h j : Vec n) (hl : ∃ x, bderiv (bderiv P h) j x = false) :
    (2 : Int) ^ n ≤ (2 : Int) ^ r * zeroMass P h j := by
  have hD : DegLe r (fun x => diffs [h, j] Pl x) := by
    intro ds hds a
    rw [← diffs_append]; exact hPl _ (by simp; omega) a
  have h1 : DegLe r (fun _ : Vec n => (1 : Int)) := by
    intro ds hds a; rw [diffs_const ds (by intro e; simp [e] at hds) 1 a]; rfl
  have hf : DegLe r (fun x => if bderiv (bderiv P h) j x then (0 : Int) else 1) := by
    refine degLe_congr (fun x => ?_) (degLe_add h1 hD)
    show (1 + (Pl x - Pl (xorVec x h) - (Pl (xorVec x j) - Pl (xorVec (xorVec x j) h))) -
      (if bderiv (bderiv P h) j x then 0 else 1)) % 2 = 0
    simp only [bderiv]
    exact xor4_cong _ _ _ _ _ _ _ _ (hcong x) (hcong (xorVec x h)) (hcong (xorVec x j))
      (hcong (xorVec (xorVec x j) h))
  obtain ⟨x0, hx0⟩ := hl
  have hm := rm_min_distance r _ (fun ds hds a => hf ds hds a) ⟨x0, by simp only [hx0]; rfl⟩
  have hb : ∀ b : Bool, (if (if b then (0 : Int) else 1) % 2 = 1 then (1 : Int) else 0) =
      if b then 0 else 1 := by intro b; cases b <;> rfl
  have hoc : oddCount (fun x => if bderiv (bderiv P h) j x then (0 : Int) else 1) =
      zeroMass P h j := by
    unfold oddCount zeroMass; apply sumVecs_congr; intro x; exact hb _
  rw [hoc] at hm; exact hm

/-- **Theorem 6.2 (forced patterns).** Let `g` be odd-integer valued with `|W_g| ≤ B`,
    `W_g ≡ s (mod 2s)`, `s = 2^k`, `k ≥ 2`, `k + 2 ≤ n`, and let `P` be its phase (degree `≤ k`
    by Theorem 2.2). For independent `h, j` with `ℓ = Δ_hΔ_j P` not identically one and
    `3E < 4B`, every label `y ∈ F₂²` occurs on a zero-second-derivative plane:
    `a_y ≥ N(4B - 3E)/(16 s B) > 0`. -/
theorem forced_patterns {n k : Nat} (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n) (g : Vec n → Int)
    (hodd : ∀ x, g x % 2 = 1) (B : Int) (hcap : ∀ a, -B ≤ walsh g a ∧ walsh g a ≤ B)
    (hres : ∀ a, walsh g a % (2 * (2 : Int) ^ k) = (2 : Int) ^ k)
    (h j : Vec n) (hh : h ≠ zeroVec) (hj : j ≠ zeroVec) (hhj : xorVec h j ≠ zeroVec)
    (hl : ∃ x, bderiv (bderiv (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) h) j x
      = false)
    (hE : 3 * (B * B - (2 : Int) ^ n) < 4 * B) (y1 y2 : Bool) :
    0 < planeCount (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) h j y1 y2 := by
  have hs := two_pow_pos k
  have hsB := s_le_of_res hs (hcap zeroVec) (hres zeroVec)
  have hA : ∀ x, x ≠ zeroVec → (2 : Int) ^ k * B *
      iabs (autoc (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) x) ≤
      (2 : Int) ^ n * (B * B - (2 : Int) ^ n) :=
    fun x hx => directional_autocorrelation g hodd _ B hs hcap hres x hx
  -- the zero locus of ℓ has mass ≥ 4N/s
  have hres' : ∀ a, walsh g a % (2 : Int) ^ (k + 1) = (2 : Int) ^ k := by
    intro a; rw [Int.pow_succ, Int.mul_comm]; exact hres a
  have hPl : DegLe (k - 2 + 2) (fun b => walsh g b / (2 : Int) ^ (k + 1)) := by
    rw [show k - 2 + 2 = k by omega]
    exact fun ds hds a => phase_degree_le hkn g hodd hres' ds hds a
  have hzm := zero_plane_bound (r := k - 2) _ _ hPl (fun a => by
    rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ k) 2]
    by_cases hq : (walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1
    · simp only [hq, decide_true, ↓reduceIte]; omega
    · simp only [hq, decide_false, Bool.false_eq_true, ↓reduceIte]; omega) h j hl
  have hk4 : (2 : Int) ^ k = 4 * (2 : Int) ^ (k - 2) := by
    rw [show (4 : Int) = 2 ^ 2 from rfl, ← int_pow_add]; congr 1; omega
  have hpd := plane_decomposition (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1))
    h j y1 y2
  have hX0 : 0 ≤ (2 : Int) ^ k * B := Int.mul_nonneg (by omega) (by omega)
  have hQ := two_pow_pos (k - 2)
  have hN := two_pow_pos n
  have t1 := neg_iabs_le_mul (sign y1) (autoc (fun a => decide ((walsh g a /
    (2 * (2 : Int) ^ k)) % 2 = 1)) h) _ (by cases y1 <;> simp [sign]) hX0
  have t2 := neg_iabs_le_mul (sign y2) (autoc (fun a => decide ((walsh g a /
    (2 * (2 : Int) ^ k)) % 2 = 1)) j) _ (by cases y2 <;> simp [sign]) hX0
  have t3 := neg_iabs_le_mul (sign y1 * sign y2) (autoc (fun a => decide ((walsh g a /
    (2 * (2 : Int) ^ k)) % 2 = 1)) (xorVec h j)) _
    (by cases y1 <;> cases y2 <;> simp [sign]) hX0
  have a1 := hA h hh
  have a2 := hA j hj
  have a3 := hA (xorVec h j) hhj
  generalize planeCount (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) h j y1 y2
    = Z at hpd ⊢
  generalize zeroMass (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) h j = A4
    at hpd hzm
  generalize autoc (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) h = R1
    at hpd t1 a1
  generalize autoc (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) j = R2
    at hpd t2 a2
  generalize autoc (fun a => decide ((walsh g a / (2 * (2 : Int) ^ k)) % 2 = 1)) (xorVec h j)
    = R3 at hpd t3 a3
  generalize sign y1 = σ1 at hpd t1 t3
  generalize sign y2 = σ2 at hpd t2 t3
  rw [hk4] at hX0 a1 a2 a3 t1 t2 t3 hsB
  generalize (2 : Int) ^ (k - 2) = Q at hX0 a1 a2 a3 t1 t2 t3 hsB hzm hQ
  generalize (2 : Int) ^ n = N at a1 a2 a3 hzm hE hN
  generalize B * B - N = E at a1 a2 a3 hE
  have hprod : 4 * Q * B * (4 * Z) = 4 * Q * B * A4 + 4 * Q * B * (σ1 * R1) +
      4 * Q * B * (σ2 * R2) + 4 * Q * B * (σ1 * σ2 * R3) := by rw [hpd]; int_ring
  have hA4 : B * (4 * N) ≤ B * (4 * (Q * A4)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have e1 : 4 * Q * B * A4 = B * (4 * (Q * A4)) := by int_ring
  have hpos : 0 < N * (4 * B - 3 * E) := Int.mul_pos (by omega) (by omega)
  have e2 : N * (4 * B - 3 * E) = B * (4 * N) - 3 * (N * E) := by int_ring
  have hgt : 0 < 4 * Q * B * (4 * Z) := by omega
  apply Classical.byContradiction; intro hz
  have : 4 * Q * B * (4 * Z) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos hX0 (by omega)
  omega

/-! ### 9.22 Partition relaxations (Theorems 5.1 and 5.3) -/

/-- Identity (2.1) summed over one frequency coset. For `u : F₂^m → ℤ` with `|W_u| ≤ B = s t`
    (`t` odd) and a sign `τ` with `W_u τ ≡ B (mod 4s)`, `Q = W_τ`, `L = 2^m`:
      `L (2sB - B²) ≤ ∑_x (2s u(x) Q(x) - L u(x)²)`. -/
theorem coset_descent {m : Nat} (u τ : Vec m → Int) (hτ : ∀ a, τ a = 1 ∨ τ a = -1)
    (s B t : Int) (hs : 0 < s) (hB : B = s * t) (ht : t % 2 = 1)
    (hcap : ∀ a, -B ≤ walsh u a ∧ walsh u a ≤ B)
    (hcong : ∀ a, (B - walsh u a * τ a) % (4 * s) = 0) :
    (2 : Int) ^ m * (2 * s * B - B * B) ≤
      sumVecs (fun x => 2 * s * u x * walsh τ x - (2 : Int) ^ m * (u x * u x)) := by
  have hpt : ∀ a, 0 ≤ 2 * s * (walsh u a * τ a) + (B * B - 2 * s * B) - walsh u a * walsh u a := by
    intro a
    obtain ⟨hj0, hj1⟩ := aligned_j_bounds hs hB ht (hcap a) (hτ a) (hcong a)
    have ed := Int.emod_add_ediv (B - walsh u a * τ a) (4 * s)
    rw [hcong a, Int.zero_add] at ed
    have hid := aligned_identity (walsh u a) (τ a) B s ((B - walsh u a * τ a) / (4 * s)) (hτ a)
      (by omega)
    generalize (B - walsh u a * τ a) / (4 * s) = j at hj0 hj1 hid
    have := Int.mul_nonneg (Int.mul_nonneg (show (0 : Int) ≤ 8 * s by omega) hj0)
      (show (0 : Int) ≤ B - s - 2 * s * j by omega)
    have e : 2 * s * (walsh u a * τ a) + (B * B - 2 * s * B) - walsh u a * walsh u a =
        2 * s * (walsh u a * τ a - B) + (B * B - walsh u a * walsh u a) := by int_ring
    rw [e, hid]; exact this
  have hsum := sumVecs_mono hpt
  rw [sumVecs_const, Int.mul_zero, sumVecs_sub, sumVecs_add, sumVecs_mul_left, sumVecs_const,
    walsh_adjoint, walsh_parseval] at hsum
  have e2 : ∀ x, 2 * s * u x * walsh τ x - (2 : Int) ^ m * (u x * u x) =
      2 * s * (u x * walsh τ x) - (2 : Int) ^ m * (u x * u x) := fun x => by int_ring
  rw [sumVecs_congr e2, sumVecs_sub, sumVecs_mul_left, sumVecs_mul_left]
  have e3 : (2 : Int) ^ m * (2 * s * B - B * B) = -((2 : Int) ^ m * (B * B - 2 * s * B)) := by
    int_ring
  omega

/-- **Theorem 5.3 (recursive local Boolean compatibility).** Split `r` input coordinates
    (`q = 2^r` cosets, `L = 2^m`) and let `u_j(x) = ∑_y g(y,x)(-1)^{j·y} = q t_j(x)` be the local
    spectrum at input `x` (a point of `q 𝒯_r` when `g` is a Boolean sign). If the full spectrum
    `W(j, a) = W_{u_j}(a)` satisfies `|W| ≤ B = s t` and `W τ ≡ B (mod 4s)`, `Q_j = W_{τ(j,·)}`,
    then for all `λ_j ≥ 0`
      `∑_x ∑_j λ_j (2 s u_j(x) Q_j(x) - L u_j(x)²) ≥ L (2sB - B²) ∑_j λ_j`,
    i.e. `∑_x ∑_j λ_j (2sq t_j Q_j - L q² t_j²) ≥ L(2sB - B²) ∑_j λ_j`; the maximum over `t ∈ 𝒯_r`
    at each `x` is at least this value. -/
theorem recursive_local_compatibility {r m : Nat} (g : Vec r → Vec m → Int)
    (τ : Vec r → Vec m → Int) (hτ : ∀ j a, τ j a = 1 ∨ τ j a = -1) (s B t : Int) (hs : 0 < s)
    (hB : B = s * t) (ht : t % 2 = 1) (hcap : ∀ j a, -B ≤ walsh2 g j a ∧ walsh2 g j a ≤ B)
    (hcong : ∀ j a, (B - walsh2 g j a * τ j a) % (4 * s) = 0) (lam : Vec r → Int)
    (hlam : ∀ j, 0 ≤ lam j) :
    (2 : Int) ^ m * (2 * s * B - B * B) * sumVecs lam ≤
      sumVecs (fun x => sumVecs (fun j => lam j *
        (2 * s * walsh (fun y => g y x) j * walsh (τ j) x -
          (2 : Int) ^ m * (walsh (fun y => g y x) j * walsh (fun y => g y x) j)))) := by
  have hj : ∀ j, lam j * ((2 : Int) ^ m * (2 * s * B - B * B)) ≤
      sumVecs (fun x => lam j * (2 * s * walsh (fun y => g y x) j * walsh (τ j) x -
        (2 : Int) ^ m * (walsh (fun y => g y x) j * walsh (fun y => g y x) j))) := by
    intro j
    rw [sumVecs_mul_left]
    exact Int.mul_le_mul_of_nonneg_left
      (coset_descent (fun x => walsh (fun y => g y x) j) (τ j) (hτ j) s B t hs hB ht
        (hcap j) (hcong j)) (hlam j)
  have := sumVecs_mono hj
  rw [sumVecs_swap] at this
  have e : sumVecs (fun j => lam j * ((2 : Int) ^ m * (2 * s * B - B * B))) =
      (2 : Int) ^ m * (2 * s * B - B * B) * sumVecs lam := by
    rw [sumVecs_mul_right, Int.mul_comm]
  omega

theorem partition_pt (a b s α β Q0 Q1 : Int) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hs : 0 ≤ s) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    2 * s * (α * ((a + b) * Q0) + β * ((a - b) * Q1)) ≤
      4 * s * (α * iabs Q0 + (if a = b then 0 else β * iabs Q1 - α * iabs Q0)) := by
  have hsα : 0 ≤ 4 * s * α := Int.mul_nonneg (by omega) hα
  have hsβ : 0 ≤ 4 * s * β := Int.mul_nonneg (by omega) hβ
  have q0 : Q0 ≤ iabs Q0 ∧ -Q0 ≤ iabs Q0 := by unfold iabs; split <;> omega
  have q1 : Q1 ≤ iabs Q1 ∧ -Q1 ≤ iabs Q1 := by unfold iabs; split <;> omega
  have p0 := Int.mul_le_mul_of_nonneg_left q0.1 hsα
  have p0' := Int.mul_le_mul_of_nonneg_left q0.2 hsα
  have p1 := Int.mul_le_mul_of_nonneg_left q1.1 hsβ
  have p1' := Int.mul_le_mul_of_nonneg_left q1.2 hsβ
  rw [Int.mul_neg] at p0' p1'
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [if_pos rfl]
    have e1 : 2 * s * (α * ((1 + 1) * Q0) + β * ((1 - 1) * Q1)) = 4 * s * α * Q0 := by int_ring
    have e2 : 4 * s * (α * iabs Q0 + 0) = 4 * s * α * iabs Q0 := by int_ring
    rw [e1, e2]; exact p0
  · rw [if_neg (by decide)]
    have e1 : 2 * s * (α * ((1 + -1) * Q0) + β * ((1 - -1) * Q1)) = 4 * s * β * Q1 := by int_ring
    have e2 : 4 * s * (α * iabs Q0 + (β * iabs Q1 - α * iabs Q0)) = 4 * s * β * iabs Q1 := by
      int_ring
    rw [e1, e2]; exact p1
  · rw [if_neg (by decide)]
    have e1 : 2 * s * (α * ((-1 + 1) * Q0) + β * ((-1 - 1) * Q1)) = -(4 * s * β * Q1) := by
      int_ring
    have e2 : 4 * s * (α * iabs Q0 + (β * iabs Q1 - α * iabs Q0)) = 4 * s * β * iabs Q1 := by
      int_ring
    rw [e1, e2]; exact p1'
  · rw [if_pos rfl]
    have e1 : 2 * s * (α * ((-1 + -1) * Q0) + β * ((-1 - -1) * Q1)) = -(4 * s * α * Q0) := by
      int_ring
    have e2 : 4 * s * (α * iabs Q0 + 0) = 4 * s * α * iabs Q0 := by int_ring
    rw [e1, e2]; exact p0'

/-- **Theorem 5.1 (exact partition relaxation).** Split one input coordinate: `g0 = g(0,·)`,
    `g1 = g(1,·)` are the two halves of a Boolean sign on `F₂^{m+1}`, `L = 2^m`. The two frequency
    halves are `W(0,·) = W_{g0+g1} = 2 W_S` and `W(1,·) = W_{g0-g1} = 2 W_D`, with phase signs
    `τ0, τ1`, `Q_i = W_{τ_i}`. Let `U = {x : g0(x) ≠ g1(x)} = supp D²`, `r = |U|`. Then
    `L - B²/4 ≤ r ≤ B²/4`, and for all `α, β ≥ 0`
      `2α ‖Q0‖₁ + 2 ∑_{x ∈ U} d(x) ≥ L [α (B - (B² - 4(L - r))/(2s)) + β (B - (B² - 4r)/(2s))]`,
    `d = β|Q1| - α|Q0|` (cleared of `2s`). Since `∑_{x ∈ U} d ≤ ∑_{i ≤ r} d_(i)`, this gives the
    stated relaxation for this `r`. -/
theorem partition_relaxation {m : Nat} (g0 g1 : Vec m → Int) (hg0 : ∀ x, g0 x = 1 ∨ g0 x = -1)
    (hg1 : ∀ x, g1 x = 1 ∨ g1 x = -1) (τ0 τ1 : Vec m → Int) (hτ0 : ∀ a, τ0 a = 1 ∨ τ0 a = -1)
    (hτ1 : ∀ a, τ1 a = 1 ∨ τ1 a = -1) (s B t : Int) (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1)
    (hcap0 : ∀ a, -B ≤ walsh (fun x => g0 x + g1 x) a ∧ walsh (fun x => g0 x + g1 x) a ≤ B)
    (hcap1 : ∀ a, -B ≤ walsh (fun x => g0 x - g1 x) a ∧ walsh (fun x => g0 x - g1 x) a ≤ B)
    (hcong0 : ∀ a, (B - walsh (fun x => g0 x + g1 x) a * τ0 a) % (4 * s) = 0)
    (hcong1 : ∀ a, (B - walsh (fun x => g0 x - g1 x) a * τ1 a) % (4 * s) = 0) :
    4 * sumVecs (fun x => if g0 x = g1 x then 0 else 1) ≤ B * B ∧
    4 * ((2 : Int) ^ m - sumVecs (fun x => if g0 x = g1 x then 0 else 1)) ≤ B * B ∧
    ∀ α β : Int, 0 ≤ α → 0 ≤ β →
      (2 : Int) ^ m * (α * (2 * s * B - B * B +
          4 * ((2 : Int) ^ m - sumVecs (fun x => if g0 x = g1 x then 0 else 1))) +
        β * (2 * s * B - B * B + 4 * sumVecs (fun x => if g0 x = g1 x then 0 else 1))) ≤
      4 * s * (α * sumVecs (fun x => iabs (walsh τ0 x)) +
        sumVecs (fun x => if g0 x = g1 x then 0 else
          β * iabs (walsh τ1 x) - α * iabs (walsh τ0 x))) := by
  have hL := two_pow_pos m
  have huu : ∀ x, (g0 x + g1 x) * (g0 x + g1 x) = 4 - 4 * (if g0 x = g1 x then 0 else 1) := by
    intro x; rcases hg0 x with h0 | h0 <;> rcases hg1 x with h1 | h1 <;> rw [h0, h1] <;> decide
  have hvv : ∀ x, (g0 x - g1 x) * (g0 x - g1 x) = 4 * (if g0 x = g1 x then 0 else 1) := by
    intro x; rcases hg0 x with h0 | h0 <;> rcases hg1 x with h1 | h1 <;> rw [h0, h1] <;> decide
  have hUU : sumVecs (fun x => (g0 x + g1 x) * (g0 x + g1 x)) =
      4 * ((2 : Int) ^ m - sumVecs (fun x => if g0 x = g1 x then 0 else 1)) := by
    rw [sumVecs_congr huu, sumVecs_sub, sumVecs_const, sumVecs_mul_left]; int_ring
  have hVV : sumVecs (fun x => (g0 x - g1 x) * (g0 x - g1 x)) =
      4 * sumVecs (fun x => if g0 x = g1 x then 0 else 1) := by
    rw [sumVecs_congr hvv, sumVecs_mul_left]
  -- interval from Parseval and the cap
  have hint : ∀ v : Vec m → Int, (∀ a, -B ≤ walsh v a ∧ walsh v a ≤ B) →
      sumVecs (fun x => v x * v x) ≤ B * B := by
    intro v hv
    have h1 := sumVecs_mono (fun a => sq_le_of_abs_le (hv a).1 (hv a).2)
    rw [walsh_parseval, sumVecs_const] at h1
    exact Int.le_of_mul_le_mul_left h1 hL
  refine ⟨by rw [← hVV]; exact hint _ hcap1, by rw [← hUU]; exact hint _ hcap0, ?_⟩
  intro α β hα hβ
  have c0 := coset_descent _ τ0 hτ0 s B t hs hB ht hcap0 hcong0
  have c1 := coset_descent _ τ1 hτ1 s B t hs hB ht hcap1 hcong1
  have hsplit : ∀ (v : Vec m → Int) (Q : Vec m → Int),
      sumVecs (fun x => 2 * s * v x * Q x - (2 : Int) ^ m * (v x * v x)) =
        2 * s * sumVecs (fun x => v x * Q x) - (2 : Int) ^ m * sumVecs (fun x => v x * v x) := by
    intro v Q
    have e : ∀ x, 2 * s * v x * Q x - (2 : Int) ^ m * (v x * v x) =
        2 * s * (v x * Q x) - (2 : Int) ^ m * (v x * v x) := fun x => by int_ring
    rw [sumVecs_congr e, sumVecs_sub, sumVecs_mul_left, sumVecs_mul_left]
  rw [hsplit, hUU] at c0
  rw [hsplit, hVV] at c1
  have hpt := sumVecs_mono (fun x => partition_pt (g0 x) (g1 x) s α β (walsh τ0 x) (walsh τ1 x)
    (hg0 x) (hg1 x) (by omega) hα hβ)
  have e1 : sumVecs (fun x => 2 * s * (α * ((g0 x + g1 x) * walsh τ0 x) +
      β * ((g0 x - g1 x) * walsh τ1 x))) =
      2 * s * (α * sumVecs (fun x => (g0 x + g1 x) * walsh τ0 x) +
        β * sumVecs (fun x => (g0 x - g1 x) * walsh τ1 x)) := by
    rw [sumVecs_mul_left, sumVecs_add, sumVecs_mul_left, sumVecs_mul_left]
  have e2 : sumVecs (fun x => 4 * s * (α * iabs (walsh τ0 x) +
      (if g0 x = g1 x then 0 else β * iabs (walsh τ1 x) - α * iabs (walsh τ0 x)))) =
      4 * s * (α * sumVecs (fun x => iabs (walsh τ0 x)) +
        sumVecs (fun x => if g0 x = g1 x then 0 else
          β * iabs (walsh τ1 x) - α * iabs (walsh τ0 x))) := by
    rw [sumVecs_mul_left, sumVecs_add, sumVecs_mul_left]
  rw [e1, e2] at hpt
  have a0 := Int.mul_le_mul_of_nonneg_left c0 hα
  have a1 := Int.mul_le_mul_of_nonneg_left c1 hβ
  generalize sumVecs (fun x => (g0 x + g1 x) * walsh τ0 x) = SU at a0 hpt
  generalize sumVecs (fun x => (g0 x - g1 x) * walsh τ1 x) = SV at a1 hpt
  generalize sumVecs (fun x => if g0 x = g1 x then (0 : Int) else 1) = ρ at a0 a1 ⊢
  generalize (2 : Int) ^ m = L at a0 a1 ⊢
  generalize 4 * s * (α * sumVecs (fun x => iabs (walsh τ0 x)) +
    sumVecs (fun x => if g0 x = g1 x then 0 else
      β * iabs (walsh τ1 x) - α * iabs (walsh τ0 x))) = RHS at hpt ⊢
  have k0 : α * (L * (2 * s * B - B * B)) ≤ α * (2 * s * SU - L * (4 * (L - ρ))) := a0
  have k1 : β * (L * (2 * s * B - B * B)) ≤ β * (2 * s * SV - L * (4 * ρ)) := a1
  have g1e : L * (α * (2 * s * B - B * B + 4 * (L - ρ)) + β * (2 * s * B - B * B + 4 * ρ)) =
      α * (L * (2 * s * B - B * B)) + β * (L * (2 * s * B - B * B)) +
        (α * (L * (4 * (L - ρ))) + β * (L * (4 * ρ))) := by int_ring
  have g2 : α * (2 * s * SU - L * (4 * (L - ρ))) + β * (2 * s * SV - L * (4 * ρ)) +
      (α * (L * (4 * (L - ρ))) + β * (L * (4 * ρ))) = 2 * s * (α * SU + β * SV) := by int_ring
  omega

/-! ### 9.23 Quartic local shapes (Proposition 7.3) -/

/-- Number of local frequencies `j` with `|V(j)| = v`. -/
def shapeCount {k : Nat} (p : Vec k → Bool) (v : Int) : Int :=
  sumVecs (fun j => if iabs (walshBool p j) = v then 1 else 0)

theorem single_le_sum {n : Nat} (f : Vec n → Int) (hf : ∀ x, 0 ≤ f x) (a : Vec n) :
    f a ≤ sumVecs f := by
  have h1 := sumVecs_mono (fun x => show (if isZeroVec (xorVec x a) then f x else 0) ≤ f x by
    split
    · exact Int.le_refl _
    · exact hf x)
  have h2 : sumVecs (fun x => if isZeroVec (xorVec x a) then f x else 0) = f a := by
    rw [← sumVecs_xor_shift a]
    have : ∀ y, (if isZeroVec (xorVec (xorVec y a) a) then f (xorVec y a) else 0) =
        (if isZeroVec y then f (xorVec y a) else 0) := by
      intro y; rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
    rw [sumVecs_congr this, sumVecs_delta_fun, xorVec_comm, xorVec_zero_right]
  omega

theorem quartic_pt (W : Int) (h4 : W % 4 = 2) (hsq : W * W ≤ 196) :
    W * W - 4 = 32 * (if iabs W = 6 then 1 else 0) + 96 * (if iabs W = 10 then 1 else 0) +
      192 * (if iabs W = 14 then 1 else 0) ∧
    (1 : Int) = (if iabs W = 2 then 1 else 0) + (if iabs W = 6 then 1 else 0) +
      (if iabs W = 10 then 1 else 0) + (if iabs W = 14 then 1 else 0) ∧
    (if ((W * W - 4) / 32) % 2 % 2 = 1 then (1 : Int) else 0) =
      (if iabs W = 6 then 1 else 0) + (if iabs W = 10 then 1 else 0) := by
  have hlo : -14 ≤ W := by
    apply Classical.byContradiction; intro h
    have := Int.mul_le_mul (show (15 : Int) ≤ -W by omega) (show (15 : Int) ≤ -W by omega)
      (by decide) (by omega)
    have e : -W * -W = W * W := by rw [Int.neg_mul_neg]
    omega
  have hhi : W ≤ 14 := by
    apply Classical.byContradiction; intro h
    have := Int.mul_le_mul (show (15 : Int) ≤ W by omega) (show (15 : Int) ≤ W by omega)
      (by decide) (by omega)
    omega
  have : W = -14 ∨ W = -10 ∨ W = -6 ∨ W = -2 ∨ W = 2 ∨ W = 6 ∨ W = 10 ∨ W = 14 := by omega
  rcases this with h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- **Proposition 7.3 (quartic local shapes).** An odd-weight Boolean function on four bits has
    absolute Walsh distribution `14¹ 2¹⁵`, `10¹ 6³ 2¹²` or `6⁶ 2¹⁰`.

    Proof: the six energy units (Theorem 7.1) split as `6`, `3+1+1+1`, `1⁶` or `3+3`. The energy
    parity `J` is odd exactly at magnitudes `6` and `10`, and has degree `≤ 2` (Theorem 7.2), so it
    is zero or has weight `≥ 4` (Lemma 1.3). This excludes `3+3`, i.e. the shape `10² 2¹⁴`. -/
theorem quartic_local_shapes (p : Vec 4 → Bool) (hodd : ¬ (2 : Int) ∣ hammingWeight p) :
    (shapeCount p 14 = 1 ∧ shapeCount p 2 = 15) ∨
    (shapeCount p 10 = 1 ∧ shapeCount p 6 = 3 ∧ shapeCount p 2 = 12) ∨
    (shapeCount p 6 = 6 ∧ shapeCount p 2 = 10) := by
  obtain ⟨hj, hsum⟩ := local_energy_quantized (k := 4) (by decide) p hodd
  have hnn : ∀ j, 0 ≤ walshBool p j * walshBool p j - 4 := by
    intro j
    have h4 := (hj j).1
    rcases (show 2 ≤ walshBool p j ∨ walshBool p j ≤ -2 by omega) with h | h
    · have := Int.mul_le_mul h h (by decide) (by omega); omega
    · have := Int.mul_le_mul (show (2 : Int) ≤ -walshBool p j by omega)
        (show (2 : Int) ≤ -walshBool p j by omega) (by decide) (by omega)
      rw [Int.neg_mul_neg] at this; omega
  have hpt : ∀ j, _ := fun j => quartic_pt (walshBool p j) (hj j).1 (by
    have := single_le_sum _ hnn j
    have e : (2 : Int) ^ 4 * (2 : Int) ^ 4 - 4 * (2 : Int) ^ 4 = 192 := by decide
    omega)
  have s1 := sumVecs_congr (fun j => (hpt j).1)
  have s2 := sumVecs_congr (fun j => (hpt j).2.1)
  rw [hsum] at s1
  rw [sumVecs_add, sumVecs_add, sumVecs_mul_left, sumVecs_mul_left, sumVecs_mul_left] at s1
  rw [sumVecs_add, sumVecs_add, sumVecs_add, sumVecs_const] at s2
  -- the energy parity has degree ≤ 2, so it vanishes or has weight ≥ 4
  have hdeg := energy_parity_degree_le_two (by decide) p hodd
  have hoc : oddCount (fun j => energyParity p j) = shapeCount p 6 + shapeCount p 10 := by
    unfold oddCount shapeCount; rw [← sumVecs_add]; apply sumVecs_congr; intro j
    exact (hpt j).2.2
  have hcases : shapeCount p 6 + shapeCount p 10 = 0 ∨
      (2 : Int) ^ 4 ≤ (2 : Int) ^ 2 * (shapeCount p 6 + shapeCount p 10) := by
    by_cases hx : ∃ j, energyParity p j % 2 = 1
    · right; rw [← hoc]; exact rm_min_distance 2 _ (fun ds hds a => hdeg ds hds a) hx
    · left; rw [← hoc]; unfold oddCount
      have : ∀ j, (if energyParity p j % 2 = 1 then (1 : Int) else 0) = 0 :=
        fun j => if_neg (fun h => hx ⟨j, h⟩)
      rw [sumVecs_congr this, sumVecs_const, Int.mul_zero]
  have hnc : ∀ v, 0 ≤ shapeCount p v := by
    intro v
    have := sumVecs_mono (fun j => show (0 : Int) ≤ if iabs (walshBool p j) = v then 1 else 0 by
      split <;> omega)
    rw [sumVecs_const, Int.mul_zero] at this; exact this
  have c2 := hnc 2; have c6 := hnc 6; have c10 := hnc 10; have c14 := hnc 14
  unfold shapeCount at hcases c2 c6 c10 c14 ⊢
  have e16 : (2 : Int) ^ 4 = 16 := by decide
  have e4 : (2 : Int) ^ 2 = 4 := by decide
  rw [e16] at s2 hcases; rw [e4] at hcases
  omega

/-! ### 9.24 Local normal form and the quintic catalogue (Section 7.3) -/

/-- `p(x ⊕ a) ⊕ c·x ⊕ b`: translation, affine addition and negation. -/
def affineMove {k : Nat} (p : Vec k → Bool) (a c : Vec k) (b : Bool) : Vec k → Bool :=
  fun x => xor (xor (p (xorVec x a)) (dot c x)) b

/-- Number of points of `p` on the hyperplane `x_i = 0`. Its parity is the ANF coefficient of the
    monomial `∏_{l ≠ i} x_l`. -/
def hyperSum {k : Nat} (p : Vec k → Bool) (i : Fin k) : Int :=
  sumVecs (fun x => (if x i then 0 else 1) * (if p x then 1 else 0))

/-- The local normal form of Section 7.3: no ANF terms of degree `k-1`, `1` or `0`. For `k = 5`
    and odd weight these are exactly the functions `x₁⋯x₅ + cubic + quadratic`. -/
def LocalNormal {k : Nat} (p : Vec k → Bool) : Prop :=
  (∀ i, hyperSum p i % 2 = 0) ∧ p zeroVec = false ∧ ∀ i, p (basisVec i) = false

theorem iabs_signed (σ W : Int) (hσ : σ = 1 ∨ σ = -1) : iabs (σ * W) = iabs W := by
  rcases hσ with rfl | rfl
  · rw [Int.one_mul]
  · rw [show -1 * W = -W by omega]; unfold iabs; split <;> split <;> omega

theorem walshBool_affineMove {k : Nat} (p : Vec k → Bool) (a c : Vec k) (b : Bool) (j : Vec k) :
    walshBool (affineMove p a c b) j =
      sign b * sign (dot (xorVec c j) a) * walshBool p (xorVec c j) := by
  unfold walshBool walsh affineMove
  have e : ∀ x, sign (xor (xor (p (xorVec x a)) (dot c x)) b) * sign (dot j x) =
      (fun y => sign b * sign (dot (xorVec c j) a) * (sign (p y) * sign (dot (xorVec c j) y)))
        (xorVec x a) := by
    intro x
    simp only [sign_xor, dot_xor_right, dot_xor_left]
    generalize sign (p (xorVec x a)) = s
    cases dot c x <;> cases dot c a <;> cases dot j x <;> cases dot j a <;> cases b <;>
      simp [sign] <;> int_ring
  rw [sumVecs_congr e, sumVecs_xor_shift a
    (fun y => sign b * sign (dot (xorVec c j) a) * (sign (p y) * sign (dot (xorVec c j) y))),
    sumVecs_mul_left]

theorem sign_pm (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem shapeCount_affineMove {k : Nat} (p : Vec k → Bool) (a c : Vec k) (b : Bool) (v : Int) :
    shapeCount (affineMove p a c b) v = shapeCount p v := by
  unfold shapeCount
  have e : ∀ j, (if iabs (walshBool (affineMove p a c b) j) = v then (1 : Int) else 0) =
      (fun j => if iabs (walshBool p j) = v then (1 : Int) else 0) (xorVec j c) := by
    intro j
    rw [walshBool_affineMove, iabs_signed _ _ (by
      rcases sign_pm b with h | h <;> rcases sign_pm (dot (xorVec c j) a) with h' | h' <;>
        rw [h, h'] <;> decide), xorVec_comm c j]
  rw [sumVecs_congr e, sumVecs_xor_shift c (fun j => if iabs (walshBool p j) = v then 1 else 0)]

theorem hammingWeight_odd_affineMove {k : Nat} (hk : 3 ≤ k) (p : Vec k → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) (a c : Vec k) (b : Bool) :
    ¬ (2 : Int) ∣ hammingWeight (affineMove p a c b) := by
  intro h
  have h4 := (walshBool_dvd_four_iff_even_wt (by omega) (affineMove p a c b) zeroVec).2 h
  rw [walshBool_affineMove, xorVec_zero_right] at h4
  have hq := ((local_energy_quantized hk p hodd).1 c).1
  rcases sign_pm b with h1 | h1 <;> rcases sign_pm (dot c a) with h2 | h2 <;>
    rw [h1, h2] at h4 <;> omega

theorem degLe_const {n r : Nat} (z : Int) : DegLe r (fun _ : Vec n => z) := by
  intro ds hds a
  rw [diffs_const ds (by intro h; simp [h] at hds) z a]; rfl

theorem coord_key (u v : Int) (x y z : Bool) :
    (((if x then u else v) - if (x ^^ y) then u else v) -
      ((if (x ^^ z) then u else v) - if (x ^^ z ^^ y) then u else v)) % 2 = 0 := by
  cases x <;> cases y <;> cases z <;> simp <;> omega

theorem degLe_coord {n : Nat} (i : Fin n) (u v : Int) :
    DegLe 1 (fun x : Vec n => if x i then u else v) := by
  intro ds hds a
  match ds, hds with
  | [d, e], _ =>
    simp only [diffs, diff, xorVec]
    exact coord_key u v (a i) (d i) (e i)

theorem hyper_affine_even {n : Nat} (hn : 3 ≤ n) (i : Fin n) (c : Vec n) (b : Bool) :
    sumVecs (fun x : Vec n => (if x i then 0 else 1) * (if xor (dot c x) b then 1 else 0)) % 2 = 0 := by
  apply sum_even_of_degLe (r := 1 + 1) (by omega)
  apply degLe_mul (degLe_coord i 0 1)
  apply degLe_xor
  · exact degLe_dot c (fun x => x) (fun l => degLe_coord l 1 0)
  · exact degLe_const _

/-- **Normalization.** Every odd-weight function on `k ≥ 3` bits is moved to local normal form by
    a translation, an affine addition and a negation (Section 7.3). -/
theorem local_normalize {k : Nat} (hk : 3 ≤ k) (p : Vec k → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) :
    ∃ a c : Vec k, ∃ b : Bool, LocalNormal (affineMove p a c b) := by
  let a : Vec k := fun i => decide (hyperSum p i % 2 = 1)
  let c : Vec k := fun i => xor (p (xorVec (basisVec i) a)) (p a)
  refine ⟨a, c, p a, ?_, ?_, ?_⟩
  · intro i
    -- the translate has even hyperplane sums
    have htr : sumVecs (fun x => (if x i then 0 else 1) * (if p (xorVec x a) then 1 else 0)) % 2
        = 0 := by
      have e : ∀ x, (if x i then (0 : Int) else 1) * (if p (xorVec x a) then 1 else 0) =
          (fun y => (if xor (y i) (a i) then (0 : Int) else 1) * (if p y then 1 else 0))
            (xorVec x a) := by
        intro x; simp only [xorVec, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [sumVecs_congr e, sumVecs_xor_shift a
        (fun y => (if xor (y i) (a i) then (0 : Int) else 1) * (if p y then 1 else 0))]
      have hw : hammingWeight p = hyperSum p i +
          sumVecs (fun y => (if y i then (1 : Int) else 0) * (if p y then 1 else 0)) := by
        unfold hammingWeight hyperSum; rw [← sumVecs_add]; apply sumVecs_congr; intro y
        cases y i <;> simp
      by_cases ha : hyperSum p i % 2 = 1
      · have hai : a i = true := by simp [a, ha]
        have e2 : ∀ y, (if xor (y i) (a i) then (0 : Int) else 1) * (if p y then 1 else 0) =
            (if y i then (1 : Int) else 0) * (if p y then 1 else 0) := by
          intro y; rw [hai]; cases y i <;> simp
        rw [sumVecs_congr e2]
        have : ¬ hammingWeight p % 2 = 0 := fun h => hodd (Int.dvd_of_emod_eq_zero h)
        omega
      · have hai : a i = false := by simp [a, ha]
        have e2 : ∀ y, (if xor (y i) (a i) then (0 : Int) else 1) * (if p y then 1 else 0) =
            (if y i then (0 : Int) else 1) * (if p y then 1 else 0) := by
          intro y; rw [hai, Bool.xor_false]
        rw [sumVecs_congr e2]; unfold hyperSum at ha; omega
    have hl := hyper_affine_even hk i c (p a)
    have hpt : ∀ x, (if x i then (0 : Int) else 1) *
        (if affineMove p a c (p a) x then 1 else 0) =
        (if x i then (0 : Int) else 1) * (if p (xorVec x a) then 1 else 0) +
        (if x i then (0 : Int) else 1) * (if xor (dot c x) (p a) then 1 else 0) -
        2 * ((if x i then (0 : Int) else 1) * (if p (xorVec x a) then 1 else 0) *
          (if xor (dot c x) (p a) then 1 else 0)) := by
      intro x; unfold affineMove; rw [Bool.xor_assoc]
      cases x i <;> cases p (xorVec x a) <;> cases xor (dot c x) (p a) <;> decide
    unfold hyperSum
    rw [sumVecs_congr hpt, sumVecs_sub, sumVecs_add, sumVecs_mul_left]
    omega
  · show xor (xor (p (xorVec zeroVec a)) (dot c zeroVec)) (p a) = false
    rw [xorVec_zero_left, dot_comm, dot_zero_left]; cases p a <;> rfl
  · intro i
    show xor (xor (p (xorVec (basisVec i) a)) (dot c (basisVec i))) (p a) = false
    rw [dot_basisVec]
    show xor (xor (p (xorVec (basisVec i) a)) (xor (p (xorVec (basisVec i) a)) (p a))) (p a) = false
    cases p (xorVec (basisVec i) a) <;> cases p a <;> rfl

/-- The absolute Walsh distribution of a five-bit function: counts at `2, 6, …, 30`. -/
def quinticShape (p : Vec 5 → Bool) : List Int :=
  [shapeCount p 2, shapeCount p 6, shapeCount p 10, shapeCount p 14, shapeCount p 18,
    shapeCount p 22, shapeCount p 26, shapeCount p 30]

/-- The sixteen rows of the quintic table in Section 7.3. -/
def quinticTable : List (List Int) :=
  [[12, 16, 4, 0, 0, 0, 0, 0], [16, 10, 6, 0, 0, 0, 0, 0], [15, 13, 3, 1, 0, 0, 0, 0],
   [19, 7, 5, 1, 0, 0, 0, 0], [18, 10, 2, 2, 0, 0, 0, 0], [22, 4, 4, 2, 0, 0, 0, 0],
   [21, 7, 1, 3, 0, 0, 0, 0], [15, 15, 1, 0, 1, 0, 0, 0], [19, 9, 3, 0, 1, 0, 0, 0],
   [18, 12, 0, 1, 1, 0, 0, 0], [22, 6, 2, 1, 1, 0, 0, 0], [28, 0, 0, 3, 1, 0, 0, 0],
   [20, 10, 1, 0, 0, 1, 0, 0], [24, 4, 3, 0, 0, 1, 0, 0], [24, 7, 0, 0, 0, 0, 1, 0],
   [31, 0, 0, 0, 0, 0, 0, 1]]

/-- **The external computation.** Every odd-weight five-bit function in local normal form has one
    of the sixteen tabulated shapes. This is the finite check done by
    `checks/quintic_catalogue.py` over the 2^20 normalized functions; it is a hypothesis here,
    not a theorem. -/
def QuinticCatalogue : Prop :=
  ∀ p : Vec 5 → Bool, ¬ (2 : Int) ∣ hammingWeight p → LocalNormal p → quinticShape p ∈ quinticTable

/-- **Quintic local shapes (Section 7.3), conditional on the computation.** Every odd-weight
    five-bit function, normalized or not, has one of the sixteen shapes. -/
theorem quintic_local_shapes (hcat : QuinticCatalogue) (p : Vec 5 → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) : quinticShape p ∈ quinticTable := by
  obtain ⟨a, c, b, hn⟩ := local_normalize (by decide) p hodd
  have h := hcat _ (hammingWeight_odd_affineMove (by decide) p hodd a c b) hn
  unfold quinticShape at h ⊢
  simp only [shapeCount_affineMove] at h
  exact h

theorem quintic_pt (W : Int) (h4 : W % 4 = 2) (hsq : W * W ≤ 900) :
    iabs W = 2 * (if iabs W = 2 then 1 else 0) + 6 * (if iabs W = 6 then 1 else 0) +
      10 * (if iabs W = 10 then 1 else 0) + 14 * (if iabs W = 14 then 1 else 0) +
      18 * (if iabs W = 18 then 1 else 0) + 22 * (if iabs W = 22 then 1 else 0) +
      26 * (if iabs W = 26 then 1 else 0) + 30 * (if iabs W = 30 then 1 else 0) ∧
    ((W * W - 4) / 32) * ((W * W - 4) / 32) = (if iabs W = 6 then 1 else 0) +
      9 * (if iabs W = 10 then 1 else 0) + 36 * (if iabs W = 14 then 1 else 0) +
      100 * (if iabs W = 18 then 1 else 0) + 225 * (if iabs W = 22 then 1 else 0) +
      441 * (if iabs W = 26 then 1 else 0) + 784 * (if iabs W = 30 then 1 else 0) := by
  have hlo : -30 ≤ W := by
    apply Classical.byContradiction; intro h
    have := Int.mul_le_mul (show (31 : Int) ≤ -W by omega) (show (31 : Int) ≤ -W by omega)
      (by decide) (by omega)
    rw [Int.neg_mul_neg] at this; omega
  have hhi : W ≤ 30 := by
    apply Classical.byContradiction; intro h
    have := Int.mul_le_mul (show (31 : Int) ≤ W by omega) (show (31 : Int) ≤ W by omega)
      (by decide) (by omega)
    omega
  have : W = -30 ∨ W = -26 ∨ W = -22 ∨ W = -18 ∨ W = -14 ∨ W = -10 ∨ W = -6 ∨ W = -2 ∨
      W = 2 ∨ W = 6 ∨ W = 10 ∨ W = 14 ∨ W = 18 ∨ W = 22 ∨ W = 26 ∨ W = 30 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst h <;> decide

/-- **Consequences of the quintic catalogue.** For an odd-weight five-bit function,
    `‖V‖₁ ≤ 160` and `∑_j e(j)² ≤ 784`, where `e(j) = (V(j)² - 4)/32` (Section 8.4). -/
theorem quintic_catalogue_bounds (hcat : QuinticCatalogue) (p : Vec 5 → Bool)
    (hodd : ¬ (2 : Int) ∣ hammingWeight p) :
    sumVecs (fun j => iabs (walshBool p j)) ≤ 160 ∧
    sumVecs (fun j => ((walshBool p j * walshBool p j - 4) / 32) *
      ((walshBool p j * walshBool p j - 4) / 32)) ≤ 784 := by
  obtain ⟨hj, hsum⟩ := local_energy_quantized (k := 5) (by decide) p hodd
  have hnn : ∀ j, 0 ≤ walshBool p j * walshBool p j - 4 := by
    intro j
    have h4 := (hj j).1
    rcases (show 2 ≤ walshBool p j ∨ walshBool p j ≤ -2 by omega) with h | h
    · have := Int.mul_le_mul h h (by decide) (by omega); omega
    · have := Int.mul_le_mul (show (2 : Int) ≤ -walshBool p j by omega)
        (show (2 : Int) ≤ -walshBool p j by omega) (by decide) (by omega)
      rw [Int.neg_mul_neg] at this; omega
  have hpt : ∀ j, _ := fun j => quintic_pt (walshBool p j) (hj j).1 (by
    have := single_le_sum _ hnn j
    have e : (2 : Int) ^ 5 * (2 : Int) ^ 5 - 4 * (2 : Int) ^ 5 = 896 := by decide
    omega)
  have s1 := sumVecs_congr (fun j => (hpt j).1)
  have s2 := sumVecs_congr (fun j => (hpt j).2)
  simp only [sumVecs_add, sumVecs_mul_left] at s1 s2
  have hm := quintic_local_shapes hcat p hodd
  unfold quinticShape quinticTable shapeCount at hm
  simp only [List.mem_cons, List.cons.injEq, List.not_mem_nil, or_false, and_true] at hm
  rw [s1, s2]
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h; omega)

/-! ### 9.26 Smith factors and lifted rank (Theorem 12.2) -/

/-- `∑_{i < n} f(i)`. -/
def fsum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + fsum n (fun i => f i.succ)

/-- Matrix product over `ℤ`. -/
def matMul {a b c : Nat} (X : Fin a → Fin b → Int) (Y : Fin b → Fin c → Int) : Fin a → Fin c → Int :=
  fun i j => fsum b (fun l => X i l * Y l j)

/-- `M` has Smith form over `ℤ/2^p` with `u` unit factors and `v` further nonzero factors: there are
    `P, Q`, invertible modulo `2^p`, with
    `P M Q ≡ diag(1, …, 1, 2^{e_{u}}, …, 2^{e_{u+v-1}}, 0, …, 0) (mod 2^p)`, `1 ≤ e_i < p`.
    (Smith factors are `2^j` up to units; the units are absorbed into `P`.) -/
def SmithProfile (p n : Nat) (M : Fin n → Fin n → Int) (u v : Nat) : Prop :=
  u + v ≤ n ∧ ∃ P P' Q Q' : Fin n → Fin n → Int, ∃ e : Fin n → Nat,
    (∀ i j, (2 : Int) ^ p ∣ matMul P P' i j - (if i = j then 1 else 0)) ∧
    (∀ i j, (2 : Int) ^ p ∣ matMul P' P i j - (if i = j then 1 else 0)) ∧
    (∀ i j, (2 : Int) ^ p ∣ matMul Q Q' i j - (if i = j then 1 else 0)) ∧
    (∀ i j, (2 : Int) ^ p ∣ matMul Q' Q i j - (if i = j then 1 else 0)) ∧
    (∀ i : Fin n, i.val < u → e i = 0) ∧
    (∀ i : Fin n, u ≤ i.val → i.val < u + v → 1 ≤ e i ∧ e i < p) ∧
    ∀ i j, (2 : Int) ^ p ∣ matMul (matMul P M) Q i j -
      (if i = j ∧ i.val < u + v then (2 : Int) ^ e i else 0)

theorem fsum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    fsum n f = fsum n g := by
  have : f = g := funext h
  rw [this]

theorem fsum_add : ∀ {n : Nat} (f g : Fin n → Int),
    fsum n (fun i => f i + g i) = fsum n f + fsum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [fsum]; rw [fsum_add (fun i => f i.succ) (fun i => g i.succ)]; omega

theorem fsum_sub : ∀ {n : Nat} (f g : Fin n → Int),
    fsum n (fun i => f i - g i) = fsum n f - fsum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [fsum]; rw [fsum_sub (fun i => f i.succ) (fun i => g i.succ)]; omega

theorem fsum_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    fsum n (fun i => c * f i) = c * fsum n f
  | 0, c, _ => by simp [fsum]
  | n + 1, c, f => by
    simp only [fsum]; rw [fsum_mul_left c (fun i => f i.succ), Int.mul_add]

theorem fsum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    fsum n (fun i => f i * c) = fsum n f * c := by
  rw [Int.mul_comm (fsum n f) c, ← fsum_mul_left]
  exact fsum_congr (fun i => Int.mul_comm _ _)

theorem fsum_zero : ∀ {n : Nat}, fsum n (fun _ => (0 : Int)) = 0
  | 0 => rfl
  | n + 1 => by simp only [fsum]; rw [fsum_zero]; rfl

theorem fsum_mono : ∀ {n : Nat} {f g : Fin n → Int}, (∀ i, f i ≤ g i) → fsum n f ≤ fsum n g
  | 0, _, _, _ => by simp [fsum]
  | n + 1, f, g, h => by
    simp only [fsum]
    have := fsum_mono (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ)
    have := h ⟨0, Nat.zero_lt_succ n⟩
    omega

theorem fsum_dvd : ∀ {n : Nat} (q : Int) (f : Fin n → Int), (∀ i, q ∣ f i) → q ∣ fsum n f
  | 0, q, _, _ => Int.dvd_zero q
  | n + 1, q, f, h => by
    simp only [fsum]
    exact Int.dvd_add (h _) (fsum_dvd q (fun i => f i.succ) (fun i => h i.succ))

theorem fsum_swap : ∀ {a b : Nat} (f : Fin a → Fin b → Int),
    fsum a (fun i => fsum b (fun j => f i j)) = fsum b (fun j => fsum a (fun i => f i j))
  | 0, b, f => by simp only [fsum]; rw [fsum_zero]
  | a + 1, b, f => by
    simp only [fsum]
    rw [fsum_swap (fun i j => f i.succ j), ← fsum_add]

theorem fsum_delta : ∀ {n : Nat} (j : Fin n) (f : Fin n → Int),
    fsum n (fun i => if i = j then f i else 0) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, ⟨0, h0⟩, f => by
    simp only [fsum]
    have : ∀ i : Fin n, (if i.succ = ⟨0, h0⟩ then f i.succ else 0) = 0 := by
      intro i; rw [if_neg (by simp [Fin.ext_iff])]
    rw [fsum_congr this, fsum_zero]; simp
  | n + 1, ⟨k + 1, hk⟩, f => by
    simp only [fsum]
    have : ∀ i : Fin n, (if i.succ = ⟨k + 1, hk⟩ then f i.succ else 0) =
        (if i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩ then f (Fin.succ i) else 0) := by
      intro i
      by_cases h : i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      · subst h; rw [if_pos (by simp [Fin.ext_iff]), if_pos rfl]
      · rw [if_neg h, if_neg]; intro h'; apply h; simp [Fin.ext_iff] at h' ⊢; omega
    rw [fsum_congr this, fsum_delta ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ),
      if_neg (by simp [Fin.ext_iff])]
    simp only [Int.zero_add]; rfl

theorem fsum_single_le {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ fsum n f := by
  rw [← fsum_delta j f]
  exact fsum_mono (fun i => by split <;> simp [hf i])

theorem sumVecs_fsum : ∀ {d n : Nat} (f : Vec d → Fin n → Int),
    sumVecs (fun x => fsum n (fun i => f x i)) = fsum n (fun i => sumVecs (fun x => f x i))
  | _, 0, _ => by simp only [fsum]; rw [sumVecs_const, Int.mul_zero]
  | _, n + 1, f => by
    simp only [fsum]
    rw [sumVecs_add, sumVecs_fsum (fun x i => f x i.succ)]

theorem list_sum_fsum {α : Type} (g : α → Int) : ∀ L : List α,
    (L.map g).sum = fsum L.length (fun l => g (L.get l))
  | [] => rfl
  | a :: L => by
    simp only [List.map, List.sum_cons, List.length_cons, fsum]
    rw [list_sum_fsum g L]; rfl

theorem list_sum_append (L1 L2 : List Int) : (L1 ++ L2).sum = L1.sum + L2.sum := by
  induction L1 with
  | nil => simp
  | cons a L ih => simp only [List.cons_append, List.sum_cons]; rw [ih]; omega

theorem xor_ind (a b : Bool) (x : Int) :
    (if (a ^^ b) then x else 0) = (if a then x else 0) + (if b then x else 0) -
      2 * (if (a && b) then x else 0) := by
  cases a <;> cases b <;> simp <;> omega

theorem support_list : ∀ {d : Nat} (S : Vec d → Bool), ∃ L : List (Vec d),
    ∀ g : Vec d → Int, sumVecs (fun x => if S x then g x else 0) = (L.map g).sum
  | 0, S => by
    refine ⟨if S (fun i => Fin.elim0 i) then [fun i => Fin.elim0 i] else [], fun g => ?_⟩
    show (if S (fun i => Fin.elim0 i) then g (fun i => Fin.elim0 i) else 0) = _
    split <;> simp
  | d + 1, S => by
    obtain ⟨L0, h0⟩ := support_list (fun v => S (consVec false v))
    obtain ⟨L1, h1⟩ := support_list (fun v => S (consVec true v))
    refine ⟨L0.map (consVec false) ++ L1.map (consVec true), fun g => ?_⟩
    show sumVecs (fun v => if S (consVec false v) then g (consVec false v) else 0) +
      sumVecs (fun v => if S (consVec true v) then g (consVec true v) else 0) = _
    rw [h0 (fun v => g (consVec false v)), h1 (fun v => g (consVec true v))]
    rw [List.map_append, list_sum_append, List.map_map, List.map_map]; rfl

theorem xor_zero_iff {n : Nat} (u v : Vec n) : isZeroVec (xorVec u v) = true ↔ u = v := by
  rw [isZeroVec_true_iff]
  constructor
  · intro h; funext i
    have := congrFun h i
    simp only [xorVec, zeroVec] at this
    cases hu : u i <;> cases hv : v i <;> simp_all
  · intro h; rw [h, xorVec_self]

theorem pow_two_le_of_lt {a b : Nat} (h : a < b) : 2 * (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  have e := int_pow_add 2 (a + 1) (b - (a + 1))
  rw [show a + 1 + (b - (a + 1)) = b by omega, Int.pow_succ] at e
  have := two_pow_pos (b - (a + 1))
  have := two_pow_pos a
  rw [e]
  have h1 : (2 : Int) ^ a * 2 * 1 ≤ (2 : Int) ^ a * 2 * (2 : Int) ^ (b - (a + 1)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-- Pigeonhole on `F₂`-vectors: an injective map `F₂^m → F₂^b` has `m ≤ b`. -/
theorem vec_pigeonhole {m b : Nat} (f : Vec m → Vec b)
    (hinj : ∀ x x', f x = f x' → x = x') : m ≤ b := by
  have hrow : ∀ x, sumVecs (fun y => if isZeroVec (xorVec (f x) y) then (1 : Int) else 0) = 1 := by
    intro x
    rw [← sumVecs_xor_shift (f x)]
    have : ∀ y, (if isZeroVec (xorVec (f x) (xorVec y (f x))) then (1 : Int) else 0) =
        if isZeroVec y then 1 else 0 := by
      intro y; rw [xorVec_comm y (f x), ← xorVec_assoc, xorVec_self, xorVec_zero_left]
    rw [sumVecs_congr this, sumVecs_delta_zero]
  have htot : sumVecs (fun y => sumVecs (fun x =>
      if isZeroVec (xorVec (f x) y) then (1 : Int) else 0)) = (2 : Int) ^ m := by
    rw [sumVecs_swap (fun y x => if isZeroVec (xorVec (f x) y) then (1 : Int) else 0),
      sumVecs_congr hrow, sumVecs_const, Int.mul_one]
  have hfib : ∀ y, sumVecs (fun x => if isZeroVec (xorVec (f x) y) then (1 : Int) else 0) ≤ 1 := by
    intro y
    generalize hF : sumVecs (fun x => if isZeroVec (xorVec (f x) y) then (1 : Int) else 0) = F
    have hpt : ∀ x, (if isZeroVec (xorVec (f x) y) then (1 : Int) else 0) * F =
        (if isZeroVec (xorVec (f x) y) then (1 : Int) else 0) := by
      intro x
      by_cases h : isZeroVec (xorVec (f x) y) = true
      · rw [if_pos h, Int.one_mul, ← hF]
        have hfx := (xor_zero_iff _ _).1 h
        have e : ∀ x', (if isZeroVec (xorVec (f x') y) then (1 : Int) else 0) =
            (fun z => if isZeroVec z then (1 : Int) else 0) (xorVec x' x) := by
          intro x'
          by_cases h1 : f x' = f x
          · have := hinj _ _ h1; subst this
            rw [if_pos ((xor_zero_iff _ _).2 hfx)]
            simp only [xorVec_self]; rw [if_pos ((isZeroVec_true_iff _).2 rfl)]
          · rw [if_neg (fun h2 => h1 (((xor_zero_iff _ _).1 h2).trans hfx.symm))]
            show (0 : Int) = if isZeroVec (xorVec x' x) then 1 else 0
            rw [if_neg (fun h2 => h1 (congrArg f ((xor_zero_iff _ _).1 h2)))]
        rw [sumVecs_congr e, sumVecs_xor_shift x (fun z => if isZeroVec z then (1 : Int) else 0),
          sumVecs_delta_zero]
      · rw [if_neg h, Int.zero_mul]
    have hsq : F * F = F := by
      have := sumVecs_congr hpt
      rw [sumVecs_mul_right, hF] at this; exact this
    have hnn : 0 ≤ F := by
      rw [← hF]
      have := sumVecs_mono (fun x => show (0 : Int) ≤
        (if isZeroVec (xorVec (f x) y) then (1 : Int) else 0) by split <;> decide)
      rw [sumVecs_const, Int.mul_zero] at this; exact this
    apply Classical.byContradiction; intro hlt
    have := Int.mul_le_mul_of_nonneg_right (show (2 : Int) ≤ F by omega) hnn
    omega
  have hle := sumVecs_mono hfib
  rw [htot, sumVecs_const, Int.mul_one] at hle
  apply Classical.byContradiction; intro hlt
  have := pow_two_le_of_lt (show b < m by omega)
  have := two_pow_pos b
  omega

/-- More than `b` vectors in `F₂^b` are dependent: rows of `A mod 2`, `b < m`. -/
theorem f2_dependent {m b : Nat} (hb : b < m) (A : Fin m → Fin b → Int) :
    ∃ y : Vec m, (∃ i, y i = true) ∧ ∀ l, (2 : Int) ∣ fsum m (fun i => if y i then A i l else 0) := by
  apply Classical.byContradiction; intro hno
  have := vec_pigeonhole
    (fun y l => decide (fsum m (fun i => if y i then A i l else 0) % 2 = 1)) (fun y y' hyy => by
      apply Classical.byContradiction; intro hne
      apply hno
      refine ⟨xorVec y y', ?_, fun l => ?_⟩
      · apply Classical.byContradiction; intro hz
        apply hne; funext i
        have : ¬ xorVec y y' i = true := fun h => hz ⟨i, h⟩
        simp only [xorVec] at this
        cases h1 : y i <;> cases h2 : y' i <;> simp_all
      · have hl := congrFun hyy l
        simp only at hl
        have hpt : ∀ i, (if xorVec y y' i then A i l else 0) =
            (if y i then A i l else 0) + (if y' i then A i l else 0) -
              2 * (if y i && y' i then A i l else 0) := by
          intro i; exact xor_ind (y i) (y' i) (A i l)
        rw [fsum_congr hpt, fsum_sub, fsum_add, fsum_mul_left]
        generalize fsum m (fun i => if y i then A i l else 0) = S1 at hl ⊢
        generalize fsum m (fun i => if y' i then A i l else 0) = S2 at hl ⊢
        by_cases h1 : S1 % 2 = 1 <;> by_cases h2 : S2 % 2 = 1 <;> simp [h1, h2] at hl <;> omega)
  omega

/-- Rows independent modulo 2. -/
def IndepRows {m n : Nat} (Y : Fin m → Fin n → Int) : Prop :=
  ∀ w : Vec m, (∃ i, w i = true) → ∃ j, fsum m (fun i => if w i then Y i j else 0) % 2 = 1

theorem exists_min_fin {m : Nat} (P : Fin m → Prop) (g : Fin m → Nat) :
    ∀ k, (∃ i, P i ∧ g i ≤ k) → ∃ i0, P i0 ∧ ∀ i, P i → g i0 ≤ g i
  | 0 => fun ⟨i, hi, hg⟩ => ⟨i, hi, fun j _ => by omega⟩
  | k + 1 => fun ⟨i, hi, hg⟩ => by
    by_cases h : ∃ j, P j ∧ g j ≤ k
    · exact exists_min_fin P g k h
    · refine ⟨i, hi, fun j hj => ?_⟩
      by_cases hj' : g j ≤ k
      · exact absurd ⟨j, hj, hj'⟩ h
      · omega

theorem two_pow_dvd_pow {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ∣ (2 : Int) ^ b := by
  have e := int_pow_add 2 a (b - a)
  rw [show a + (b - a) = b by omega] at e
  rw [e]; exact Int.dvd_mul_right _ _

/-- One descent step: if `b < m`, the 2-adic exponents can be lowered by one in total. -/
theorem key_step {m b n : Nat} (C : Fin b → Fin n → Int) (A : Fin m → Fin b → Int)
    (Y : Fin m → Fin n → Int) (e : Fin m → Nat) (hY : IndepRows Y)
    (hrel : ∀ i j, (2 : Int) ^ (e i + 1) ∣
      fsum b (fun l => A i l * C l j) - (2 : Int) ^ (e i) * Y i j)
    (hb : b < m) :
    ∃ (A' : Fin m → Fin b → Int) (Y' : Fin m → Fin n → Int) (e' : Fin m → Nat), IndepRows Y' ∧
      (∀ i j, (2 : Int) ^ (e' i + 1) ∣
        fsum b (fun l => A' i l * C l j) - (2 : Int) ^ (e' i) * Y' i j) ∧
      fsum m (fun i => (e' i : Int)) + 1 = fsum m (fun i => (e i : Int)) := by
  obtain ⟨y, ⟨i1, hi1⟩, hdep⟩ := f2_dependent hb A
  obtain ⟨i0, hi0, hmin⟩ := exists_min_fin (fun i => y i = true) e (e i1) ⟨i1, hi1, Nat.le_refl _⟩
  let y' : Vec m := fun i => y i && decide (e i = e i0)
  have hy'0 : y' i0 = true := by simp [y', hi0]
  let z : Fin b → Int := fun l => fsum m (fun i => if y i then A i l else 0) / 2
  have hz : ∀ l, fsum m (fun i => if y i then A i l else 0) = 2 * z l := fun l => by
    have := hdep l; simp only [z]; omega
  let Yt : Fin n → Int := fun j => fsum m (fun i => if y' i then Y i j else 0)
  have hcomb : ∀ j, (2 : Int) ^ (e i0 + 1) ∣
      2 * fsum b (fun l => z l * C l j) - (2 : Int) ^ (e i0) * Yt j := by
    intro j
    have e1 : 2 * fsum b (fun l => z l * C l j) =
        fsum m (fun i => if y i then fsum b (fun l => A i l * C l j) else 0) := by
      have : ∀ i, (if y i then fsum b (fun l => A i l * C l j) else 0) =
          fsum b (fun l => (if y i then A i l else 0) * C l j) := by
        intro i; cases y i
        · simp only [if_neg Bool.false_ne_true, Int.zero_mul]; rw [fsum_zero]
        · rfl
      rw [fsum_congr this, fsum_swap, ← fsum_mul_left]
      apply fsum_congr; intro l
      rw [fsum_mul_right (fun i => if y i then A i l else 0) (C l j), hz l, Int.mul_assoc]
    have hpt : ∀ i, (2 : Int) ^ (e i0 + 1) ∣
        (if y i then fsum b (fun l => A i l * C l j) else 0) -
          (2 : Int) ^ (e i0) * (if y' i then Y i j else 0) := by
      intro i
      by_cases hyi : y i = true
      · have hge := hmin i hyi
        have h1 := Int.dvd_trans (two_pow_dvd_pow (show e i0 + 1 ≤ e i + 1 by omega)) (hrel i j)
        rw [if_pos hyi]
        by_cases heq : e i = e i0
        · have : y' i = true := by simp [y', hyi, heq]
          rw [if_pos this, ← heq]; exact hrel i j
        · have : y' i = false := by simp [y', hyi, heq]
          rw [if_neg (by simp [this]), Int.mul_zero, Int.sub_zero]
          have h2 : (2 : Int) ^ (e i0 + 1) ∣ (2 : Int) ^ e i * Y i j :=
            Int.dvd_trans (two_pow_dvd_pow (show e i0 + 1 ≤ e i by omega)) (Int.dvd_mul_right _ _)
          have := Int.dvd_add h1 h2
          rwa [Int.sub_add_cancel] at this
      · have hy : y i = false := by simpa using hyi
        have : y' i = false := by simp [y', hy]
        rw [if_neg (by simp [hy]), if_neg (by simp [this]), Int.mul_zero, Int.sub_zero]
        exact Int.dvd_zero _
    have := fsum_dvd _ _ hpt
    rw [fsum_sub, fsum_mul_left] at this
    rw [e1]; exact this
  -- the minimal exponent is positive, else the combined row contradicts independence
  obtain ⟨j0, hj0⟩ := hY y' ⟨i0, hy'0⟩
  cases hμ : e i0 with
  | zero =>
    exfalso
    have := hcomb j0
    rw [hμ] at this
    simp only [Nat.zero_add, Int.pow_succ, Int.pow_zero, Int.one_mul] at this
    simp only [Yt] at this
    omega
  | succ μ =>
    have hhalf : ∀ j, (2 : Int) ^ (μ + 1) ∣ fsum b (fun l => z l * C l j) - (2 : Int) ^ μ * Yt j := by
      intro j
      have h := hcomb j
      rw [hμ] at h
      obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      have e2 : (2 : Int) ^ (μ + 1 + 1) = 2 * (2 * (2 : Int) ^ μ) := by
        rw [Int.pow_succ, Int.pow_succ]; int_ring
      have e3 : (2 : Int) ^ (μ + 1) = 2 * (2 : Int) ^ μ := by
        rw [Int.pow_succ]; int_ring
      rw [e2, e3] at hc; rw [e3]
      generalize fsum b (fun l => z l * C l j) = X at hc ⊢
      generalize (2 : Int) ^ μ = Q at hc ⊢
      apply Int.eq_of_mul_eq_mul_left (show (2 : Int) ≠ 0 by decide)
      have l1 : 2 * (X - Q * Yt j) = 2 * X - 2 * Q * Yt j := by int_ring
      have l2 : 2 * (2 * Q * c) = 2 * (2 * Q) * c := by int_ring
      rw [l1, l2]; exact hc
    refine ⟨fun i => if i = i0 then z else A i, fun i => if i = i0 then Yt else Y i,
      fun i => if i = i0 then μ else e i, ?_, ?_, ?_⟩
    · -- independence survives the row operation
      intro w hw
      let w2 : Vec m := fun i => if i = i0 then w i0 else xor (w i) (w i0 && y' i)
      have hw2 : ∃ i, w2 i = true := by
        by_cases h0 : w i0 = true
        · exact ⟨i0, by simp [w2, h0]⟩
        · obtain ⟨i, hi⟩ := hw
          refine ⟨i, ?_⟩
          have h0' : w i0 = false := by simpa using h0
          by_cases hii : i = i0
          · subst hii; exact absurd hi h0
          · simp [w2, hii, h0', hi]
      obtain ⟨j, hj⟩ := hY w2 hw2
      refine ⟨j, ?_⟩
      have hsplit : fsum m (fun i => if w i then (if i = i0 then Yt else Y i) j else 0) =
          fsum m (fun i => if (w i && !decide (i = i0)) then Y i j else 0) +
            fsum m (fun i => if (w i0 && y' i) then Y i j else 0) := by
        have : ∀ i, (if w i then (if i = i0 then Yt else Y i) j else 0) =
            (if (w i && !decide (i = i0)) then Y i j else 0) +
              (if i = i0 then (if w i0 then Yt j else 0) else 0) := by
          intro i
          by_cases hii : i = i0
          · subst hii; cases w i <;> simp
          · simp [hii]
        rw [fsum_congr this, fsum_add, fsum_delta]
        congr 1
        cases w i0
        · simp only [if_neg Bool.false_ne_true, Bool.false_and]; rw [fsum_zero]
        · rw [if_pos rfl]; exact fsum_congr (fun i => by simp)
      have hmod : (2 : Int) ∣ fsum m (fun i => if w2 i then Y i j else 0) -
          (fsum m (fun i => if (w i && !decide (i = i0)) then Y i j else 0) +
            fsum m (fun i => if (w i0 && y' i) then Y i j else 0)) := by
        rw [← fsum_add, ← fsum_sub]
        apply fsum_dvd; intro i
        by_cases hii : i = i0
        · rw [hii]
          have hw2i : w2 i0 = w i0 := by simp [w2]
          rw [hw2i, hy'0]
          cases w i0 <;> simp <;> exact Int.dvd_zero 2
        · have hw2i : w2 i = xor (w i) (w i0 && y' i) := by simp [w2, hii]
          have hwi : (w i && !decide (i = i0)) = w i := by simp [hii]
          rw [hw2i, hwi, xor_ind]
          apply Int.dvd_of_emod_eq_zero; omega
      rw [hsplit]; omega
    · intro i j
      by_cases hii : i = i0
      · subst hii; simp only [if_pos rfl]; exact hhalf j
      · simp only [if_neg hii]; exact hrel i j
    · have : ∀ i, ((if i = i0 then μ else e i : Nat) : Int) =
          (e i : Int) - (if i = i0 then 1 else 0) := by
        intro i
        by_cases hii : i = i0
        · rw [if_pos hii, if_pos hii, hii, hμ]; omega
        · rw [if_neg hii, if_neg hii]; omega
      rw [fsum_congr this, fsum_sub, fsum_delta]; omega

/-- The valuation descent: if `A C ≡ 2^{e_i} Y` row by row (modulo `2^{e_i+1}`) with the rows of
    `Y` independent modulo 2, then `A` has at least as many columns as rows. -/
theorem key_rank {m b n : Nat} (C : Fin b → Fin n → Int) : ∀ (N : Nat)
    (A : Fin m → Fin b → Int) (Y : Fin m → Fin n → Int) (e : Fin m → Nat),
    fsum m (fun i => (e i : Int)) ≤ N → IndepRows Y →
    (∀ i j, (2 : Int) ^ (e i + 1) ∣ fsum b (fun l => A i l * C l j) - (2 : Int) ^ (e i) * Y i j) →
    m ≤ b := by
  intro N
  induction N with
  | zero =>
    intro A Y e hN hY hrel
    apply Classical.byContradiction; intro hb
    obtain ⟨A', Y', e', -, -, hs⟩ := key_step C A Y e hY hrel (by omega)
    have := fsum_mono (n := m) (f := fun _ => (0 : Int)) (g := fun i => (e' i : Int))
      (fun i => Int.ofNat_nonneg _)
    rw [fsum_zero] at this; omega
  | succ N ih =>
    intro A Y e hN hY hrel
    apply Classical.byContradiction; intro hb
    obtain ⟨A', Y', e', hY', hrel', hs⟩ := key_step C A Y e hY hrel (by omega)
    exact hb (ih A' Y' e' (by omega) hY' hrel')

theorem indep_id {m : Nat} : IndepRows (fun i j : Fin m => if i = j then (1 : Int) else 0) := by
  intro w ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have : ∀ l, (if w l then (if l = i then (1 : Int) else 0) else 0) =
      if l = i then (if w l then 1 else 0) else 0 := by
    intro l; by_cases h : l = i <;> simp [h]
  rw [fsum_congr this, fsum_delta, hi]; decide

/-- A diagonal pattern `2^{e_i}` on `m` rows, realized modulo `2^{e_i+1}` by the defect sum over a
    support `S`, needs at least `m` support points. -/
theorem key_support {d m : Nat} (S : Vec d → Bool) (a c : Vec d → Fin m → Int)
    (e : Fin m → Nat)
    (hrel : ∀ i j, (2 : Int) ^ (e i + 1) ∣ sumVecs (fun x => if S x then a x i * c x j else 0) -
      (if i = j then (2 : Int) ^ (e i) else 0)) :
    (m : Int) ≤ sumVecs (fun x => if S x then 1 else 0) := by
  obtain ⟨L, hL⟩ := support_list S
  have hk := key_rank (fun l j => c (L.get l) j)
    (fsum m (fun i => (e i : Int))).toNat (fun i l => a (L.get l) i)
    (fun i j => if i = j then (1 : Int) else 0) e (by omega) indep_id (fun i j => by
      have h := hrel i j
      rw [hL (fun x => a x i * c x j), list_sum_fsum] at h
      have e1 : (if i = j then (2 : Int) ^ (e i) else 0) =
          (2 : Int) ^ (e i) * (if i = j then 1 else 0) := by split <;> simp
      rw [e1] at h; exact h)
  rw [hL (fun _ => 1), list_sum_fsum, show fsum L.length (fun _ => (1 : Int)) = L.length from ?_]
  · exact Int.ofNat_le.mpr hk
  · clear hL hk; induction L with
    | nil => rfl
    | cons a L ih => simp only [List.length_cons, fsum]; rw [ih]; omega

theorem pmq_defect {d n : Nat} (r : Vec d → Int) (φ : Vec d → Fin n → Int)
    (P Q : Fin n → Fin n → Int) (i j : Fin n) :
    matMul (matMul P (fun k k' => sumVecs (fun x => r x * φ x k * φ x k'))) Q i j =
      sumVecs (fun x => r x * fsum n (fun k => P i k * φ x k) * fsum n (fun k => φ x k * Q k j)) := by
  unfold matMul
  have h1 : ∀ k', fsum n (fun k => P i k * sumVecs (fun x => r x * φ x k * φ x k')) =
      sumVecs (fun x => r x * fsum n (fun k => P i k * φ x k) * φ x k') := by
    intro k'
    have : ∀ k, P i k * sumVecs (fun x => r x * φ x k * φ x k') =
        sumVecs (fun x => P i k * (r x * φ x k * φ x k')) := fun k => (sumVecs_mul_left _ _).symm
    rw [fsum_congr this, ← sumVecs_fsum]
    apply sumVecs_congr; intro x
    rw [Int.mul_assoc, ← fsum_mul_right, ← fsum_mul_left]
    apply fsum_congr; intro k; int_ring
  rw [fsum_congr (fun k' => by rw [h1 k'])]
  have : ∀ k', sumVecs (fun x => r x * fsum n (fun k => P i k * φ x k) * φ x k') * Q k' j =
      sumVecs (fun x => r x * fsum n (fun k => P i k * φ x k) * (φ x k' * Q k' j)) := by
    intro k'; rw [← sumVecs_mul_right]; apply sumVecs_congr; intro x; int_ring
  rw [fsum_congr this, ← sumVecs_fsum]
  apply sumVecs_congr; intro x
  rw [fsum_mul_left]

theorem pmq_congr {n : Nat} (q : Int) (P Q M N : Fin n → Fin n → Int)
    (h : ∀ i j, q ∣ M i j - N i j) (i j : Fin n) :
    q ∣ matMul (matMul P M) Q i j - matMul (matMul P N) Q i j := by
  unfold matMul
  rw [← fsum_sub]
  apply fsum_dvd; intro k'
  rw [← Int.sub_mul, ← fsum_sub]
  refine Int.dvd_trans ?_ (Int.dvd_mul_right _ _)
  apply fsum_dvd; intro k
  rw [← Int.mul_sub]; exact Int.dvd_trans (h k k') (Int.dvd_mul_left _ _)

def embF {m n : Nat} (h : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩

theorem diag_emb {n m U : Nat} (hm : m ≤ U) (hmn : m ≤ n) (f : Fin n → Int)
    (i j : Fin m) :
    (if embF hmn i = embF hmn j ∧ (embF hmn i).val < U then f (embF hmn i) else 0) =
      (if i = j then f (embF hmn i) else 0) := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos ⟨rfl, show i.val < U by have := i.isLt; omega⟩, if_pos rfl]
  · rw [if_neg hij, if_neg]
    intro ⟨h1, _⟩
    have h2 := congrArg Fin.val h1
    exact hij (Fin.ext h2)

/-- **Theorem 12.2 (lifted rank), counting form.** Let `M` be the lifted moment matrix of
    Theorem 12.1 over `ℤ/2^p`, `p ≥ 1`, i.e. `M ≡ ∑_x r(x) φ(x) φ(x)ᵀ (mod 2^p)` over the points
    `x` of the flat (feature vectors `φ(x)`, defect field `r`). If `M` has `u` unit Smith factors
    and `v` other nonzero Smith factors, then at least `u` odd defects and at least `u + v` defects
    occur. -/
theorem lifted_rank_count {d n p : Nat} (hp : 1 ≤ p) (r : Vec d → Int) (φ : Vec d → Fin n → Int)
    (M : Fin n → Fin n → Int)
    (hM : ∀ i j, (2 : Int) ^ p ∣ M i j - sumVecs (fun x => r x * φ x i * φ x j))
    (u v : Nat) (hS : SmithProfile p n M u v) :
    (u : Int) ≤ sumVecs (fun x => if r x % 2 = 1 then 1 else 0) ∧
    ((u + v : Nat) : Int) ≤ sumVecs (fun x => if r x = 0 then 0 else 1) := by
  obtain ⟨huv, P, _, Q, _, e, -, -, -, -, he0, he1, hD⟩ := hS
  have hcong : ∀ i j, (2 : Int) ^ p ∣ matMul (matMul P M) Q i j -
      sumVecs (fun x => r x * fsum n (fun k => P i k * φ x k) * fsum n (fun k => φ x k * Q k j)) := by
    intro i j; rw [← pmq_defect]; exact pmq_congr _ P Q M _ hM i j
  have hdiag : ∀ i j, (2 : Int) ^ p ∣
      sumVecs (fun x => r x * fsum n (fun k => P i k * φ x k) * fsum n (fun k => φ x k * Q k j)) -
        (if i = j ∧ i.val < u + v then (2 : Int) ^ e i else 0) := by
    intro i j
    have := Int.dvd_sub (hD i j) (hcong i j)
    rwa [show ∀ a b c : Int, a - c - (a - b) = b - c from fun a b c => by omega] at this
  have hu_n : u ≤ n := by omega
  constructor
  · -- unit factors: work modulo 2 with the odd defects
    have hk := key_support (fun x => decide (r x % 2 = 1))
      (fun x i => r x * fsum n (fun k => P (embF hu_n i) k * φ x k))
      (fun x j => fsum n (fun k => φ x k * Q k (embF hu_n j))) (fun _ => 0) (fun i j => by
        have h := hdiag (embF hu_n i) (embF hu_n j)
        rw [diag_emb (U := u + v) (by omega) hu_n (fun a => (2 : Int) ^ e a) i j,
          he0 _ (by show i.val < u; exact i.isLt)] at h
        have h2 := Int.dvd_trans (two_pow_dvd_pow (a := 1) hp) h
        rw [show (2 : Int) ^ 1 = 2 from rfl] at h2
        simp only [Nat.zero_add, show (2 : Int) ^ 1 = 2 from rfl, show (2 : Int) ^ 0 = 1 from rfl]
        have h3 : (2 : Int) ∣ sumVecs (fun x => r x * fsum n (fun k => P (embF hu_n i) k * φ x k) *
              fsum n (fun k => φ x k * Q k (embF hu_n j))) -
            sumVecs (fun x => if decide (r x % 2 = 1) then
              r x * fsum n (fun k => P (embF hu_n i) k * φ x k) *
                fsum n (fun k => φ x k * Q k (embF hu_n j)) else 0) := by
          rw [← sumVecs_sub]
          apply sumVecs_dvd; intro x
          by_cases hx : r x % 2 = 1
          · rw [if_pos (by simp [hx]), Int.sub_self]; exact Int.dvd_zero 2
          · rw [if_neg (by simp [hx]), Int.sub_zero, Int.mul_assoc]
            exact Int.dvd_trans (show (2 : Int) ∣ r x by omega) (Int.dvd_mul_right _ _)
        have := Int.dvd_sub h2 h3
        rwa [show ∀ a b c : Int, a - c - (a - b) = b - c from fun a b c => by omega] at this)
    have e2 : sumVecs (fun x => if decide (r x % 2 = 1) then (1 : Int) else 0) =
        sumVecs (fun x => if r x % 2 = 1 then 1 else 0) := by
      apply sumVecs_congr; intro x; by_cases hx : r x % 2 = 1 <;> simp [hx]
    rw [← e2]; exact hk
  · -- all nonzero factors: work modulo 2^p with all defects
    have hk := key_support (fun x => decide (r x ≠ 0))
      (fun x i => r x * fsum n (fun k => P (embF huv i) k * φ x k))
      (fun x j => fsum n (fun k => φ x k * Q k (embF huv j)))
      (fun i => e (embF huv i)) (fun i j => by
        have h := hdiag (embF huv i) (embF huv j)
        rw [diag_emb (U := u + v) (Nat.le_refl _) huv (fun a => (2 : Int) ^ e a) i j] at h
        have hlt : e (embF huv i) + 1 ≤ p := by
          by_cases hiu : i.val < u
          · rw [he0 _ hiu]; omega
          · have := he1 (embF huv i) (by show u ≤ i.val; omega) (by show i.val < u + v; exact i.isLt)
            omega
        have h2 := Int.dvd_trans (two_pow_dvd_pow hlt) h
        have e1 : sumVecs (fun x => if decide (r x ≠ 0) then
            r x * fsum n (fun k => P (embF huv i) k * φ x k) *
              fsum n (fun k => φ x k * Q k (embF huv j)) else 0) =
            sumVecs (fun x => r x * fsum n (fun k => P (embF huv i) k * φ x k) *
              fsum n (fun k => φ x k * Q k (embF huv j))) := by
          apply sumVecs_congr; intro x
          by_cases hx : r x = 0
          · rw [if_neg (by simp [hx]), hx]; simp
          · rw [if_pos (by simp [hx])]
        rw [e1]; exact h2)
    have e2 : sumVecs (fun x => if decide (r x ≠ 0) then (1 : Int) else 0) =
        sumVecs (fun x => if r x = 0 then 0 else 1) := by
      apply sumVecs_congr; intro x; by_cases hx : r x = 0 <;> simp [hx]
    rw [← e2]; exact hk

/-- **Theorem 12.2, energy form.** With `W = s(tτ + 4r)` on the flat (`|W| ≤ B = st`,
    `t ≡ 1 (mod 4)`, `B ≥ 3s`), every defect costs `c₀ = 4s(B-s)` and every odd defect
    `c₁ = 8s(B-2s)`, so `∑_x (B² - W(x)²) ≥ c₁ u + c₀ v`. -/
theorem lifted_rank_energy {d n p : Nat} (hp : 1 ≤ p) (s B t : Int) (hs : 0 < s) (hB : B = s * t)
    (ht : t % 4 = 1) (h3 : 3 * s ≤ B) (τ r W : Vec d → Int) (hτ : ∀ x, τ x = 1 ∨ τ x = -1)
    (hW : ∀ x, W x = s * (t * τ x + 4 * r x)) (hcap : ∀ x, -B ≤ W x ∧ W x ≤ B)
    (φ : Vec d → Fin n → Int) (M : Fin n → Fin n → Int)
    (hM : ∀ i j, (2 : Int) ^ p ∣ M i j - sumVecs (fun x => r x * φ x i * φ x j))
    (u v : Nat) (hS : SmithProfile p n M u v) :
    8 * s * (B - 2 * s) * u + 4 * s * (B - s) * v ≤ sumVecs (fun x => B * B - W x * W x) := by
  obtain ⟨hu, huv⟩ := lifted_rank_count hp r φ M hM u v hS
  have ht2 : t % 2 = 1 := by omega
  have hpt : ∀ x, 4 * s * (B - s) * (if r x = 0 then 0 else 1) +
      4 * s * (B - 3 * s) * (if r x % 2 = 1 then 1 else 0) ≤ B * B - W x * W x := by
    intro x
    have hWτ : B - W x * τ x = 4 * s * (-(r x * τ x)) := by
      rw [hW x, hB]; rcases hτ x with h | h <;> rw [h] <;> int_ring
    have hcong : (B - W x * τ x) % (4 * s) = 0 := by
      rw [hWτ]; exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)
    have hj : (B - W x * τ x) / (4 * s) = -(r x * τ x) := by
      rw [hWτ]; exact Int.mul_ediv_cancel_left _ (by omega)
    obtain ⟨d0, d1, d2⟩ := aligned_deficit hs hB ht2 (hcap x) (hτ x) hcong
    rw [hj] at d1 d2
    have hc : 0 ≤ 4 * s * (B - 3 * s) := Int.mul_nonneg (by omega) (by omega)
    have hc' : 8 * s * (B - 2 * s) = 4 * s * (B - s) + 4 * s * (B - 3 * s) := by int_ring
    by_cases hr : r x = 0
    · rw [if_pos hr, if_neg (by rw [hr]; decide)]; omega
    · rw [if_neg hr]
      have hne : -(r x * τ x) ≠ 0 := by rcases hτ x with h | h <;> rw [h] <;> omega
      have := d1 hne
      by_cases ho : r x % 2 = 1
      · rw [if_pos ho]
        have := d2 ht (by rcases hτ x with h | h <;> rw [h] <;> omega)
        omega
      · rw [if_neg ho]; omega
  have hsum := sumVecs_mono hpt
  rw [sumVecs_add, sumVecs_mul_left, sumVecs_mul_left] at hsum
  have hc0 : 0 ≤ 4 * s * (B - s) := Int.mul_nonneg (by omega) (by omega)
  have hc : 0 ≤ 4 * s * (B - 3 * s) := Int.mul_nonneg (by omega) (by omega)
  have a1 := Int.mul_le_mul_of_nonneg_left huv hc0
  have a2 := Int.mul_le_mul_of_nonneg_left hu hc
  have e : 8 * s * (B - 2 * s) * (u : Int) + 4 * s * (B - s) * (v : Int) =
      4 * s * (B - s) * ((u + v : Nat) : Int) + 4 * s * (B - 3 * s) * (u : Int) := by
    simp only [Int.ofNat_add]; int_ring
  omega

/-! ### 9.27 Block conservation (Theorem 8.3) -/

theorem walsh_xor_freq {n : Nat} (f : Vec n → Int) (ξ w : Vec n) :
    walsh f (xorVec ξ w) = walsh (fun z => f z * sign (dot w z)) ξ := by
  unfold walsh; apply sumVecs_congr; intro z
  rw [dot_xor_left, sign_xor]; int_ring

theorem walsh_plancherel {n : Nat} (f g : Vec n → Int) :
    sumVecs (fun a => walsh f a * walsh g a) = (2 : Int) ^ n * sumVecs (fun x => f x * g x) := by
  rw [walsh_adjoint f (walsh g)]
  simp only [walsh_walsh]
  rw [← sumVecs_mul_left]; apply sumVecs_congr; intro x; int_ring

/-- The block correlation `L² C_j(w) = ∑_ξ Q_j(ξ) Q_j(ξ + w)`, with
    `Q_j(ξ) = ∑_z V_z(j) (-1)^{ξ·z}`, equals `L ∑_z V_z(j)² (-1)^{w·z}` (`L = 2^d`). -/
theorem block_correlation {d k : Nat} (V : Vec d → Vec k → Int) (j : Vec k) (w : Vec d) :
    sumVecs (fun ξ => walsh (fun z => V z j) ξ * walsh (fun z => V z j) (xorVec ξ w)) =
      (2 : Int) ^ d * sumVecs (fun z => V z j * V z j * sign (dot w z)) := by
  simp only [walsh_xor_freq]
  rw [walsh_plancherel]
  congr 1; apply sumVecs_congr; intro z; int_ring

theorem sum_sign_dot_right {n : Nat} (w : Vec n) (hw : w ≠ zeroVec) :
    sumVecs (fun z => sign (dot w z)) = 0 := by
  have : ∀ z, sign (dot w z) = sign (dot z w) := fun z => by rw [dot_comm]
  rw [sumVecs_congr this, sum_sign_dot_left]
  rw [if_neg (fun h => hw ((isZeroVec_true_iff w).1 h))]

theorem variance_identity (L S1 S2 : Int) :
    L * (16 * L + 256 * S1 + 1024 * S2) - (4 * L + 32 * S1) * (4 * L + 32 * S1) =
      1024 * (L * S2 - S1 * S1) := by
  int_ring

/-- **Theorem 8.3 (block conservation).** Let `V_z(j)` be local spectra on the `L = 2^d`
    transverse points `z`, with constant local energy `∑_j V_z(j)² = q²` and
    `V_z(j)² = 4 + 32 e_z(j)`, and let `G_j(w) = ∑_ξ Q_j(ξ) Q_j(ξ+w) = L² C_j(w)`. Then
    `∑_j G_j(w) = 0` for `w ≠ 0`, and
    `∑_j ∑_{w ≠ 0} G_j(w)² = 1024 L² ∑_j (L ∑_z e_z(j)² - (∑_z e_z(j))²)`.
    Since `L² V_H = ∑_j (L ∑_z e_z(j)² - (∑_z e_z(j))²)`, this is `∑_j ∑_{w≠0} C_j(w)² = 1024 V_H`. -/
theorem block_conservation {d k : Nat} (V : Vec d → Vec k → Int) (q : Int)
    (hloc : ∀ z, sumVecs (fun j => V z j * V z j) = q * q) (e : Vec d → Vec k → Int)
    (he : ∀ z j, V z j * V z j = 4 + 32 * e z j) :
    (∀ w : Vec d, w ≠ zeroVec → sumVecs (fun j => sumVecs (fun ξ =>
        walsh (fun z => V z j) ξ * walsh (fun z => V z j) (xorVec ξ w))) = 0) ∧
    sumVecs (fun j => sumVecs (fun w => if isZeroVec w then 0 else
        sumVecs (fun ξ => walsh (fun z => V z j) ξ * walsh (fun z => V z j) (xorVec ξ w)) *
        sumVecs (fun ξ => walsh (fun z => V z j) ξ * walsh (fun z => V z j) (xorVec ξ w)))) =
      1024 * (2 : Int) ^ d * (2 : Int) ^ d * sumVecs (fun j =>
        (2 : Int) ^ d * sumVecs (fun z => e z j * e z j) -
          sumVecs (fun z => e z j) * sumVecs (fun z => e z j)) := by
  simp only [block_correlation]
  constructor
  · intro w hw
    rw [sumVecs_mul_left, sumVecs_swap]
    have : ∀ z, sumVecs (fun j => V z j * V z j * sign (dot w z)) = q * q * sign (dot w z) := by
      intro z; rw [sumVecs_mul_right, hloc]
    rw [sumVecs_congr this, sumVecs_mul_left, sum_sign_dot_right w hw]; simp
  · rw [← sumVecs_mul_left]
    apply sumVecs_congr; intro j
    -- F(z) = V_z(j)², G(w) = L · Ŵ_F(w)
    have hG : ∀ w, (2 : Int) ^ d * sumVecs (fun z => V z j * V z j * sign (dot w z)) =
        (2 : Int) ^ d * walsh (fun z => V z j * V z j) w := fun w => rfl
    simp only [hG]
    have hsplit : ∀ w, (if isZeroVec w then (0 : Int) else
        (2 : Int) ^ d * walsh (fun z => V z j * V z j) w *
          ((2 : Int) ^ d * walsh (fun z => V z j * V z j) w)) =
        (2 : Int) ^ d * (2 : Int) ^ d *
          (walsh (fun z => V z j * V z j) w * walsh (fun z => V z j * V z j) w) -
        (if isZeroVec w then (2 : Int) ^ d * walsh (fun z => V z j * V z j) w *
          ((2 : Int) ^ d * walsh (fun z => V z j * V z j) w) else 0) := by
      intro w; split
      · int_ring
      · int_ring
    rw [sumVecs_congr hsplit, sumVecs_sub, sumVecs_mul_left, walsh_parseval, sumVecs_delta_fun]
    have h0 : walsh (fun z => V z j * V z j) zeroVec = sumVecs (fun z => V z j * V z j) := by
      unfold walsh; apply sumVecs_congr; intro z; rw [dot_zero_left]; simp [sign]
    rw [h0]
    have hF : sumVecs (fun z => V z j * V z j) =
        4 * (2 : Int) ^ d + 32 * sumVecs (fun z => e z j) := by
      rw [sumVecs_congr (fun z => he z j), sumVecs_add, sumVecs_const, sumVecs_mul_left]; int_ring
    have hF2 : sumVecs (fun z => V z j * V z j * (V z j * V z j)) =
        16 * (2 : Int) ^ d + 256 * sumVecs (fun z => e z j) +
          1024 * sumVecs (fun z => e z j * e z j) := by
      have : ∀ z, V z j * V z j * (V z j * V z j) = 16 + 256 * e z j + 1024 * (e z j * e z j) := by
        intro z; rw [he z j]; int_ring
      rw [sumVecs_congr this, sumVecs_add, sumVecs_add, sumVecs_const, sumVecs_mul_left,
        sumVecs_mul_left]; int_ring
    rw [hF, hF2]
    generalize (2 : Int) ^ d = L
    generalize sumVecs (fun z => e z j) = S1
    generalize sumVecs (fun z => e z j * e z j) = S2
    have hv := variance_identity L S1 S2
    have e1 : L * L * (L * (16 * L + 256 * S1 + 1024 * S2)) -
        L * (4 * L + 32 * S1) * (L * (4 * L + 32 * S1)) =
        L * L * (L * (16 * L + 256 * S1 + 1024 * S2) - (4 * L + 32 * S1) * (4 * L + 32 * S1)) := by
      int_ring
    rw [e1, hv]; int_ring

/-! ### 9.28 Pfaffians and rank propagation (8.1) -/

/-- Perfect-matching expansion along the first index, with fuel. -/
def pfAux {n : Nat} (M : Fin n → Fin n → Int) : Nat → List (Fin n) → Int
  | 0, _ => 1
  | _ + 1, [] => 1
  | f + 1, i :: rest => (rest.map (fun j => M i j * pfAux M f (rest.erase j))).sum

/-- The Pfaffian of the principal submatrix of `M` on the index list `I`, modulo two: expansion
    along the first index, `Pf(i :: I') = ∑_{j ∈ I'} M_ij Pf(I' ∖ j)`. Signs are dropped, which is
    exact modulo 2. -/
def pf2 {n : Nat} (M : Fin n → Fin n → Int) (I : List (Fin n)) : Int := pfAux M I.length I

theorem degLe_list_sum {d r : Nat} {α : Type} (g : α → Vec d → Int) : ∀ (L : List α),
    (∀ a ∈ L, DegLe r (g a)) → DegLe r (fun z => (L.map (fun a => g a z)).sum)
  | [], _ => degLe_const 0
  | a :: L, h => by
    simp only [List.map, List.sum_cons]
    exact degLe_add (h a (List.mem_cons_self _ _))
      (degLe_list_sum g L (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem degLe_eq {d r s : Nat} {f : Vec d → Int} (h : DegLe r f) (hrs : r = s) :
    DegLe s f := hrs ▸ h

theorem pfAux_degree {d n a : Nat} (M : Vec d → Fin n → Fin n → Int)
    (hM : ∀ i j, DegLe a (fun z => M z i j)) : ∀ (f : Nat) (I : List (Fin n)),
    DegLe (a * ((I.length + 1) / 2)) (fun z => pfAux (M z) f I)
  | 0, _ => degLe_const 1
  | _ + 1, [] => degLe_const 1
  | f + 1, i :: rest => by
    show DegLe _ (fun z => (rest.map (fun j => M z i j * pfAux (M z) f (rest.erase j))).sum)
    apply degLe_list_sum (fun j z => M z i j * pfAux (M z) f (rest.erase j))
    intro j hj
    have hlen : (rest.erase j).length = rest.length - 1 := List.length_erase_of_mem hj
    have hpos : 1 ≤ rest.length := by
      cases rest with
      | nil => simp at hj
      | cons _ _ => simp
    have h := degLe_mul (hM i j) (pfAux_degree M hM f (rest.erase j))
    apply degLe_eq h
    rw [hlen, show rest.length - 1 + 1 = rest.length by omega, List.length_cons,
      show (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 by omega, Nat.mul_succ, Nat.add_comm]

/-- **(8.1), Pfaffian form.** If the entries of a matrix field `M(z)` have degree at most `a` in
    `z` (`a = 2` for the quadratic field (7.1), `a = 1` for an affine one), every `2r × 2r`
    principal Pfaffian has degree at most `a r`. Hence if it is odd somewhere it is odd on at least
    a `2^{-ar}` fraction of the transverse points (Lemma 1.3). An odd principal `2r`-Pfaffian means
    `rank M(z) ≥ 2r` over `F₂`. -/
theorem pfaffian_degree {d n a : Nat} (M : Vec d → Fin n → Fin n → Int)
    (hM : ∀ i j, DegLe a (fun z => M z i j)) (I : List (Fin n)) :
    DegLe (a * ((I.length + 1) / 2)) (fun z => pf2 (M z) I) :=
  pfAux_degree M hM I.length I

theorem rank_propagation {d n a r : Nat} (M : Vec d → Fin n → Fin n → Int)
    (hM : ∀ i j, DegLe a (fun z => M z i j)) (I : List (Fin n)) (hI : I.length = 2 * r)
    (h0 : ∃ z, pf2 (M z) I % 2 = 1) :
    (2 : Int) ^ d ≤ (2 : Int) ^ (a * r) * oddCount (fun z => pf2 (M z) I) := by
  have h := pfaffian_degree M hM I
  rw [hI, show (2 * r + 1) / 2 = r by omega] at h
  exact rm_min_distance (a * r) _ (fun ds hds x => h ds hds x) h0

/-! ### 9.29 Pfaffians and alternating rank over F₂ -/

/-- `M` is alternating modulo 2: even diagonal, symmetric modulo 2. -/
def Alt2 {n : Nat} (M : Fin n → Fin n → Int) : Prop :=
  (∀ i, M i i % 2 = 0) ∧ ∀ i j, (M i j - M j i) % 2 = 0

/-- `M x` over `F₂`. -/
def mulVec2 {n : Nat} (M : Fin n → Fin n → Int) (x : Vec n) : Vec n :=
  fun k => decide (fsum n (fun l => if x l then M k l else 0) % 2 = 1)

/-- The number of `x ∈ F₂^n` with `M x = 0` over `F₂`. -/
def kerCount {n : Nat} (M : Fin n → Fin n → Int) : Int :=
  sumVecs (fun x => if isZeroVec (mulVec2 M x) then 1 else 0)

/-- `rank_{F₂} M ≥ t`, by rank–nullity: `|ker M| ≤ 2^{n-t}`. -/
def RankGe {n : Nat} (M : Fin n → Fin n → Int) (t : Nat) : Prop :=
  (2 : Int) ^ t * kerCount M ≤ (2 : Int) ^ n

/-- The Schur complement at the pivot `(i, j)` over `F₂`:
    `M'_{kl} = M_{kl} + M_{ki} M_{jl} + M_{kj} M_{il}`. -/
def schur {n : Nat} (M : Fin n → Fin n → Int) (i j : Fin n) : Fin n → Fin n → Int :=
  fun k l => M k l + M k i * M j l + M k j * M i l

/- parity helpers -/
theorem two_dvd_mul_of_left {a : Int} (b : Int) (h : a % 2 = 0) : (a * b) % 2 = 0 :=
  Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_of_emod_eq_zero h) (Int.dvd_mul_right a b))

theorem two_dvd_mul_of_right (a : Int) {b : Int} (h : b % 2 = 0) : (a * b) % 2 = 0 :=
  Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_of_emod_eq_zero h) (Int.dvd_mul_left a b))

theorem mul_cong2 {a a' b b' : Int} (h1 : (a - a') % 2 = 0) (h2 : (b - b') % 2 = 0) :
    (a * b - a' * b') % 2 = 0 := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by int_ring
  rw [e]
  have := two_dvd_mul_of_right a h2
  have := two_dvd_mul_of_left b' h1
  omega

theorem odd_mul_cong {a : Int} (b : Int) (h : a % 2 = 1) : (a * b - b) % 2 = 0 := by
  have e : a * b - b = (a - 1) * b := by int_ring
  rw [e]; exact two_dvd_mul_of_left b (by omega)

/- list sums -/
theorem lsum_add {α : Type} (L : List α) (f g : α → Int) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map, List.sum_cons]; rw [ih]; omega

theorem lsum_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    (L.map (fun a => c * f a)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map, List.sum_cons]; rw [ih, Int.mul_add]

theorem lsum_mul_assoc_left {α : Type} (L : List α) (c : Int) (f g : α → Int) :
    (L.map (fun a => c * f a * g a)).sum = c * (L.map (fun a => f a * g a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map, List.sum_cons]; rw [ih, Int.mul_add, Int.mul_assoc]

theorem lsum_congr {α : Type} (L : List α) (f g : α → Int) (h : ∀ a ∈ L, f a = g a) :
    (L.map f).sum = (L.map g).sum := by
  rw [List.map_congr_left h]

theorem lsum_mod2 {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ a ∈ L, (f a - g a) % 2 = 0) : ((L.map f).sum - (L.map g).sum) % 2 = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map, List.sum_cons]
    have h1 := h a (List.mem_cons_self _ _)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem lsum_even {α : Type} (L : List α) (f : α → Int) (h : ∀ a ∈ L, f a % 2 = 0) :
    (L.map f).sum % 2 = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map, List.sum_cons]
    have h1 := h a (List.mem_cons_self _ _)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem ne_of_mem_not_mem {n : Nat} {L : List (Fin n)} {a b : Fin n} (ha : a ∈ L)
    (hb : b ∉ L) : b ≠ a := fun e => hb (by rw [e]; exact ha)

theorem erase_cons_ne {n : Nat} {a c : Fin n} (L : List (Fin n)) (h : a ≠ c) :
    (a :: L).erase c = a :: L.erase c :=
  List.erase_cons_tail (fun hb => h (beq_iff_eq.mp hb))

theorem lsum_erase {n : Nat} (g : Fin n → Int) : ∀ (L : List (Fin n)) (t : Fin n), t ∈ L →
    (L.map g).sum = g t + ((L.erase t).map g).sum
  | [], _, ht => absurd ht (List.not_mem_nil _)
  | a :: L, t, ht => by
    by_cases hat : a = t
    · subst hat; rw [List.erase_cons_head]; rfl
    · have ht' : t ∈ L := by
        rcases List.mem_cons.mp ht with h | h
        · exact absurd h.symm hat
        · exact h
      rw [erase_cons_ne L hat]
      simp only [List.map, List.sum_cons]
      rw [lsum_erase g L t ht']; omega

theorem mem_erase_ne {n : Nat} {L : List (Fin n)} (hL : L.Nodup) {c t : Fin n}
    (h : c ∈ L.erase t) : c ≠ t ∧ c ∈ L :=
  (List.Nodup.mem_erase_iff hL).mp h

/-- Exchange of a double sum over ordered pairs of distinct elements. -/
theorem lsum_exchange {n : Nat} (F : Fin n → Fin n → Int) : ∀ (X : List (Fin n)), X.Nodup →
    (X.map (fun c => ((X.erase c).map (fun d => F c d)).sum)).sum =
    (X.map (fun d => ((X.erase d).map (fun c => F c d)).sum)).sum
  | [], _ => rfl
  | a :: X, h => by
    rw [List.nodup_cons] at h
    obtain ⟨ha, hX⟩ := h
    have er : ∀ c ∈ X, (a :: X).erase c = a :: X.erase c := fun c hc =>
      erase_cons_ne X (ne_of_mem_not_mem hc ha)
    simp only [List.map, List.sum_cons, List.erase_cons_head]
    rw [lsum_congr X (fun c => (((a :: X).erase c).map (fun d => F c d)).sum)
        (fun c => F c a + ((X.erase c).map (fun d => F c d)).sum)
        (fun c hc => by dsimp only; rw [er c hc]; simp only [List.map, List.sum_cons]),
      lsum_congr X (fun d => (((a :: X).erase d).map (fun c => F c d)).sum)
        (fun d => F a d + ((X.erase d).map (fun c => F c d)).sum)
        (fun d hd => by dsimp only; rw [er d hd]; simp only [List.map, List.sum_cons]),
      lsum_add, lsum_add, lsum_exchange F X hX]
    have e1 : (X.map (fun d => F a d)).sum = (X.map (F a)).sum := rfl
    have e2 : (X.map (fun c => F c a)).sum = (X.map (fun c => F c a)).sum := rfl
    omega

/-- A double sum of a symmetric (mod 2) function over ordered pairs is even. -/
theorem lsum_sym_even {n : Nat} (F : Fin n → Fin n → Int)
    (hF : ∀ c d, (F c d - F d c) % 2 = 0) : ∀ (X : List (Fin n)), X.Nodup →
    (X.map (fun c => ((X.erase c).map (fun d => F c d)).sum)).sum % 2 = 0
  | [], _ => by simp
  | a :: X, h => by
    rw [List.nodup_cons] at h
    obtain ⟨ha, hX⟩ := h
    have er : ∀ c ∈ X, (a :: X).erase c = a :: X.erase c := fun c hc =>
      erase_cons_ne X (ne_of_mem_not_mem hc ha)
    simp only [List.map, List.sum_cons, List.erase_cons_head]
    rw [lsum_congr X (fun c => (((a :: X).erase c).map (fun d => F c d)).sum)
        (fun c => F c a + ((X.erase c).map (fun d => F c d)).sum)
        (fun c hc => by dsimp only; rw [er c hc]; simp only [List.map, List.sum_cons]), lsum_add]
    have h1 := lsum_mod2 X (fun c => F c a) (fun c => F a c) (fun c _ => hF c a)
    have h2 := lsum_sym_even F hF X hX
    omega

/- Pfaffian basics -/
theorem pfAux_fuel {n : Nat} (M : Fin n → Fin n → Int) : ∀ (f g : Nat) (L : List (Fin n)),
    L.length ≤ 2 * f → L.length ≤ 2 * g → pfAux M f L = pfAux M g L
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, [], _, _ => rfl
  | 0, _ + 1, _ :: _, h, _ => by simp at h
  | _ + 1, 0, [], _, _ => rfl
  | _ + 1, 0, _ :: _, _, h => by simp at h
  | _ + 1, _ + 1, [], _, _ => rfl
  | f + 1, g + 1, i :: rest, h1, h2 => by
    simp only [pfAux]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hl := List.length_erase_of_mem hj
    simp only [List.length_cons] at h1 h2
    rw [pfAux_fuel M f g (rest.erase j) (by omega) (by omega)]

theorem pf2_nil {n : Nat} (M : Fin n → Fin n → Int) : pf2 M [] = 1 := rfl

theorem pf2_cons {n : Nat} (M : Fin n → Fin n → Int) (i : Fin n) (rest : List (Fin n)) :
    pf2 M (i :: rest) = (rest.map (fun j => M i j * pf2 M (rest.erase j))).sum := by
  show pfAux M (rest.length + 1) (i :: rest) = _
  simp only [pfAux]
  apply lsum_congr
  intro j hj
  have hl := List.length_erase_of_mem hj
  unfold pf2
  rw [pfAux_fuel M rest.length (rest.erase j).length (rest.erase j) (by omega) (by omega)]

/-- Expansion along the pair `a, b` at the front. -/
theorem pf2_two {n : Nat} (M : Fin n → Fin n → Int) (a b : Fin n) (Z : List (Fin n))
    (hb : b ∉ Z) :
    pf2 M (a :: b :: Z) = M a b * pf2 M Z + (Z.map (fun z => M a z * pf2 M (b :: Z.erase z))).sum := by
  rw [pf2_cons]
  simp only [List.map, List.sum_cons, List.erase_cons_head]
  congr 1
  apply lsum_congr
  intro z hz
  rw [erase_cons_ne Z (ne_of_mem_not_mem hz hb)]

/-- **Expansion along any element** (modulo 2). -/
theorem pf_expand {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) : ∀ (N : Nat)
    (L : List (Fin n)), L.length ≤ N → L.Nodup → ∀ t ∈ L,
    (pf2 M L - pf2 M (t :: L.erase t)) % 2 = 0
  | 0, [], _, _, t, ht => absurd ht (List.not_mem_nil _)
  | 0, _ :: _, h, _, _, _ => by simp at h
  | _ + 1, [], _, _, t, ht => absurd ht (List.not_mem_nil _)
  | N + 1, a :: L, hN, hnd, t, ht => by
    by_cases hta : t = a
    · subst hta; rw [List.erase_cons_head]; simp
    · have htL : t ∈ L := by
        rcases List.mem_cons.mp ht with h | h
        · exact absurd h hta
        · exact h
      rw [List.nodup_cons] at hnd
      obtain ⟨haL, hL⟩ := hnd
      simp only [List.length_cons] at hN
      obtain ⟨X, hXe⟩ : ∃ X, L.erase t = X := ⟨_, rfl⟩
      have hX : X.Nodup := by rw [← hXe]; exact hL.erase t
      have haX : a ∉ X := by rw [← hXe]; exact fun h => haL (List.mem_of_mem_erase h)
      -- left side
      rw [pf2_cons, lsum_erase _ L t htL, hXe]
      -- inner expansions along t
      have hin : ∀ c ∈ X, (M a c * pf2 M (L.erase c) -
          M a c * ((X.erase c).map (fun d => M t d * pf2 M ((X.erase c).erase d))).sum) % 2 = 0 := by
        intro c hc
        have hc' := hc
        rw [← hXe] at hc'
        obtain ⟨hct, hcL⟩ := mem_erase_ne hL hc'
        have htc : t ∈ L.erase c := (List.mem_erase_of_ne (fun e => hct e.symm)).mpr htL
        have ih := pf_expand M hM N (L.erase c)
          (by rw [List.length_erase_of_mem hcL]; omega) (hL.erase c) t htc
        rw [pf2_cons, List.erase_comm, hXe] at ih
        exact mul_cong2 (show (M a c - M a c) % 2 = 0 by simp) ih
      have hl := lsum_mod2 X _ _ hin
      -- right side
      rw [erase_cons_ne L (fun e => hta e.symm), hXe, pf2_cons]
      simp only [List.map, List.sum_cons, List.erase_cons_head]
      rw [lsum_congr X (fun d => M t d * pf2 M ((a :: X).erase d))
        (fun d => (((X.erase d).map (fun c => M a c * M t d * pf2 M ((X.erase c).erase d))).sum))
        (fun d hd => by
          dsimp only
          rw [erase_cons_ne X (ne_of_mem_not_mem hd haX), pf2_cons, ← lsum_mul_left]
          apply lsum_congr; intro c _; dsimp only
          rw [List.erase_comm]; int_ring)]
      rw [← lsum_exchange (fun c d => M a c * M t d * pf2 M ((X.erase c).erase d)) X hX]
      have hr : (X.map (fun c => M a c *
            ((X.erase c).map (fun d => M t d * pf2 M ((X.erase c).erase d))).sum)).sum =
          (X.map (fun c => ((X.erase c).map
            (fun d => M a c * M t d * pf2 M ((X.erase c).erase d))).sum)).sum := by
        apply lsum_congr; intro c _; dsimp only
        rw [← lsum_mul_left]; apply lsum_congr; intro d _; dsimp only; int_ring
      have hsym := mul_cong2 (hM.2 a t) (show (pf2 M X - pf2 M X) % 2 = 0 by simp)
      omega

/-- Moving an element of the tail to the second position (modulo 2). -/
theorem pf_front2 {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n)
    (rest : List (Fin n)) (hnd : (i :: rest).Nodup) (hj : j ∈ rest) :
    (pf2 M (i :: rest) - pf2 M (i :: j :: rest.erase j)) % 2 = 0 := by
  rw [List.nodup_cons] at hnd
  obtain ⟨_, hr⟩ := hnd
  have hjX : j ∉ rest.erase j := fun h => (mem_erase_ne hr h).1 rfl
  rw [pf2_cons, lsum_erase _ rest j hj, pf2_two M i j (rest.erase j) hjX]
  have h := lsum_mod2 (rest.erase j) (fun w => M i w * pf2 M (rest.erase w))
    (fun w => M i w * pf2 M (j :: (rest.erase j).erase w)) (fun w hw => by
      obtain ⟨hwj, hwr⟩ := mem_erase_ne hr hw
      have hjw : j ∈ rest.erase w := (List.mem_erase_of_ne (fun e => hwj e.symm)).mpr hj
      have := pf_expand M hM _ (rest.erase w) (Nat.le_refl _) (hr.erase w) j hjw
      rw [List.erase_comm] at this
      exact mul_cong2 (show (M i w - M i w) % 2 = 0 by simp) this)
  omega

/-- A row and column that vanish modulo 2 kill every Pfaffian containing that index. -/
theorem pf_zero_row {n : Nat} (M : Fin n → Fin n → Int) (k : Fin n)
    (hrow : ∀ l, M k l % 2 = 0) (hcol : ∀ l, M l k % 2 = 0) : ∀ (N : Nat) (L : List (Fin n)),
    L.length ≤ N → k ∈ L → pf2 M L % 2 = 0
  | _, [], _, hk => absurd hk (List.not_mem_nil _)
  | 0, _ :: _, h, _ => by simp at h
  | N + 1, a :: L, hN, hk => by
    rw [pf2_cons]
    apply lsum_even; intro c hc
    by_cases hak : a = k
    · subst hak; exact two_dvd_mul_of_left _ (hrow c)
    · have hkL : k ∈ L := by
        rcases List.mem_cons.mp hk with h | h
        · exact absurd h.symm hak
        · exact h
      by_cases hck : c = k
      · subst hck; exact two_dvd_mul_of_left _ (hcol a)
      · simp only [List.length_cons] at hN
        exact two_dvd_mul_of_right _ (pf_zero_row M k hrow hcol N (L.erase c)
          (by rw [List.length_erase_of_mem hc]; omega)
          ((List.mem_erase_of_ne (fun e => hck e.symm)).mpr hkL))

/-- `∑_y M_{by} Pf(a, b, Y∖y) ≡ Pf(b, Y)` when `M_{ab}` is odd. -/
theorem pf_sum_lemma {n : Nat} (M : Fin n → Fin n → Int) (a b : Fin n)
    (hab : M a b % 2 = 1) (Y : List (Fin n)) (hY : Y.Nodup) (hbY : b ∉ Y) :
    ((Y.map (fun y => M b y * pf2 M (a :: b :: Y.erase y))).sum - pf2 M (b :: Y)) % 2 = 0 := by
  have hb' : ∀ y ∈ Y, b ∉ Y.erase y := fun y _ h => hbY (List.mem_of_mem_erase h)
  rw [lsum_congr Y _ (fun y => M a b * (M b y * pf2 M (Y.erase y)) +
      ((Y.erase y).map (fun z => M b y * (M a z * pf2 M (b :: (Y.erase y).erase z)))).sum)
      (fun y hy => by
        dsimp only
        rw [pf2_two M a b _ (hb' y hy), Int.mul_add, ← lsum_mul_left]; int_ring),
    lsum_add, lsum_mul_left, ← pf2_cons]
  have h1 := odd_mul_cong (pf2 M (b :: Y)) hab
  rw [lsum_exchange (fun y z => M b y * (M a z * pf2 M (b :: (Y.erase y).erase z))) Y hY]
  have h2 : (Y.map (fun z => ((Y.erase z).map
      (fun y => M b y * (M a z * pf2 M (b :: (Y.erase y).erase z)))).sum)).sum % 2 = 0 := by
    apply lsum_even; intro z hz
    have hXz : (Y.erase z).Nodup := hY.erase z
    rw [lsum_congr (Y.erase z) _ (fun y => M a z * (((Y.erase z).erase y).map
        (fun w => M b y * M b w * pf2 M (((Y.erase z).erase y).erase w))).sum) (fun y _ => by
        dsimp only
        rw [List.erase_comm y z Y, pf2_cons, lsum_mul_assoc_left]; int_ring), lsum_mul_left]
    apply two_dvd_mul_of_right
    apply lsum_sym_even (fun y w => M b y * M b w * pf2 M (((Y.erase z).erase y).erase w)) _ _ hXz
    intro y w
    dsimp only
    rw [List.erase_comm y w (Y.erase z)]
    have : M b y * M b w * pf2 M (((Y.erase z).erase w).erase y) -
        M b w * M b y * pf2 M (((Y.erase z).erase w).erase y) = 0 := by int_ring
    omega
  omega

theorem schur_row_i {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n)
    (hij : M i j % 2 = 1) (l : Fin n) : schur M i j i l % 2 = 0 := by
  unfold schur
  have h1 := two_dvd_mul_of_left (M j l) (hM.1 i)
  have h2 := odd_mul_cong (M i l) hij
  omega

theorem schur_col_i {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n)
    (hij : M i j % 2 = 1) (k : Fin n) : schur M i j k i % 2 = 0 := by
  unfold schur
  have hji : M j i % 2 = 1 := by have := hM.2 i j; omega
  have h1 := two_dvd_mul_of_right (M k j) (hM.1 i)
  have h2 : (M k i * M j i - M k i) % 2 = 0 := by
    have := odd_mul_cong (M k i) hji
    rw [Int.mul_comm] at this; exact this
  omega

theorem schur_row_j {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n)
    (hij : M i j % 2 = 1) (l : Fin n) : schur M i j j l % 2 = 0 := by
  unfold schur
  have hji : M j i % 2 = 1 := by have := hM.2 i j; omega
  have h1 := two_dvd_mul_of_left (M i l) (hM.1 j)
  have h2 := odd_mul_cong (M j l) hji
  omega

theorem schur_col_j {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n)
    (hij : M i j % 2 = 1) (k : Fin n) : schur M i j k j % 2 = 0 := by
  unfold schur
  have h1 := two_dvd_mul_of_right (M k i) (hM.1 j)
  have h2 : (M k j * M i j - M k j) % 2 = 0 := by
    have := odd_mul_cong (M k j) hij
    rw [Int.mul_comm] at this; exact this
  omega

theorem schur_alt {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n) :
    Alt2 (schur M i j) := by
  constructor
  · intro k; unfold schur
    have h1 : (M k i * M j k - M k i * M k j) % 2 = 0 :=
      mul_cong2 (show (M k i - M k i) % 2 = 0 by simp) (hM.2 j k)
    have h2 : (M k j * M i k - M k j * M k i) % 2 = 0 :=
      mul_cong2 (show (M k j - M k j) % 2 = 0 by simp) (hM.2 i k)
    have h3 : M k i * M k j = M k j * M k i := Int.mul_comm _ _
    have := hM.1 k
    omega
  · intro k l; unfold schur
    have h1 : (M k i * M j l - M l j * M i k) % 2 = 0 := by
      have := mul_cong2 (hM.2 k i) (hM.2 j l)
      rw [Int.mul_comm (M i k) (M l j)] at this; exact this
    have h2 : (M k j * M i l - M l i * M j k) % 2 = 0 := by
      have := mul_cong2 (hM.2 k j) (hM.2 i l)
      rw [Int.mul_comm (M j k) (M l i)] at this; exact this
    have := hM.2 k l
    omega

/-- **The Schur–Pfaffian identity** modulo 2: `Pf_M(i, j, X) ≡ Pf_{M'}(X)` for an odd pivot. -/
theorem pf_schur {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n)
    (hij : M i j % 2 = 1) (hne : i ≠ j) : ∀ (N : Nat) (X : List (Fin n)), X.length ≤ N →
    X.Nodup → i ∉ X → j ∉ X → (pf2 M (i :: j :: X) - pf2 (schur M i j) X) % 2 = 0
  | _, [], _, _, _, _ => by
    rw [pf2_two M i j [] (List.not_mem_nil _)]; simp [pf2_nil]; omega
  | 0, _ :: _, h, _, _, _ => by simp at h
  | N + 1, x :: Y, hN, hnd, hi, hj => by
    simp only [List.length_cons] at hN
    rw [List.nodup_cons] at hnd
    obtain ⟨hxY, hY⟩ := hnd
    have hxi : x ≠ i := fun e => hi (by rw [← e]; exact List.mem_cons_self _ _)
    have hxj : x ≠ j := fun e => hj (by rw [← e]; exact List.mem_cons_self _ _)
    have hiY : i ∉ Y := fun h => hi (List.mem_cons_of_mem _ h)
    have hjY : j ∉ Y := fun h => hj (List.mem_cons_of_mem _ h)
    have hji : M j i % 2 = 1 := by have := hM.2 i j; omega
    -- Q(y) = Pf_M(i, j, Y ∖ y)
    -- right side: expand the Schur Pfaffian along x and use the induction hypothesis
    rw [pf2_cons (schur M i j) x Y]
    have hR := lsum_mod2 Y (fun y => schur M i j x y * pf2 (schur M i j) (Y.erase y))
      (fun y => schur M i j x y * pf2 M (i :: j :: Y.erase y)) (fun y hy => by
        have ih := pf_schur M hM i j hij hne N (Y.erase y)
          (by rw [List.length_erase_of_mem hy]; omega) (hY.erase y)
          (fun h => hiY (List.mem_of_mem_erase h)) (fun h => hjY (List.mem_of_mem_erase h))
        exact mul_cong2 (show (schur M i j x y - schur M i j x y) % 2 = 0 by simp)
          (show _ by omega))
    have hsplit : (Y.map (fun y => schur M i j x y * pf2 M (i :: j :: Y.erase y))).sum =
        (Y.map (fun y => M x y * pf2 M (i :: j :: Y.erase y))).sum +
        M x i * (Y.map (fun y => M j y * pf2 M (i :: j :: Y.erase y))).sum +
        M x j * (Y.map (fun y => M i y * pf2 M (i :: j :: Y.erase y))).sum := by
      rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add, ← lsum_add]
      apply lsum_congr; intro y _; dsimp only; unfold schur; int_ring
    -- E1 and E2
    have hE1 := pf_sum_lemma M i j hij Y hY hjY
    have hE2 : ((Y.map (fun y => M i y * pf2 M (i :: j :: Y.erase y))).sum - pf2 M (i :: Y)) % 2 = 0 := by
      have hsw := lsum_mod2 Y (fun y => M i y * pf2 M (i :: j :: Y.erase y))
        (fun y => M i y * pf2 M (j :: i :: Y.erase y)) (fun y hy => by
          have := pf_expand M hM _ (i :: j :: Y.erase y) (Nat.le_refl _)
            (by
              rw [List.nodup_cons, List.nodup_cons]
              exact ⟨fun h => by
                  rcases List.mem_cons.mp h with h | h
                  · exact hne h
                  · exact hiY (List.mem_of_mem_erase h),
                ⟨fun h => hjY (List.mem_of_mem_erase h), hY.erase y⟩⟩)
            j (List.mem_cons_of_mem _ (List.mem_cons_self _ _))
          rw [erase_cons_ne _ hne, List.erase_cons_head] at this
          exact mul_cong2 (show (M i y - M i y) % 2 = 0 by simp) this)
      have := pf_sum_lemma M j i hji Y hY hiY
      omega
    -- left side: expand along x
    have hL := pf_expand M hM _ (i :: j :: x :: Y) (Nat.le_refl _)
      (by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
        refine ⟨fun h => ?_, fun h => ?_, hxY, hY⟩
        · rcases List.mem_cons.mp h with h | h
          · exact hne h
          · exact hi h
        · exact hj h)
      x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    rw [erase_cons_ne _ (fun e => hxi e.symm), erase_cons_ne _ (fun e => hxj e.symm),
      List.erase_cons_head, pf2_cons M x (i :: j :: Y)] at hL
    simp only [List.map, List.sum_cons, List.erase_cons_head] at hL
    rw [erase_cons_ne _ hne, List.erase_cons_head] at hL
    rw [lsum_congr Y (fun d => M x d * pf2 M ((i :: j :: Y).erase d))
      (fun y => M x y * pf2 M (i :: j :: Y.erase y)) (fun y hy => by
        dsimp only
        rw [erase_cons_ne _ (ne_of_mem_not_mem hy hiY), erase_cons_ne _ (ne_of_mem_not_mem hy hjY)])] at hL
    have c1 := mul_cong2 (show (M x i - M x i) % 2 = 0 by simp) hE1
    have c2 := mul_cong2 (show (M x j - M x j) % 2 = 0 by simp) hE2
    rw [hsplit] at hR
    omega

/- linear algebra over F₂ -/
theorem dec_congr {a b : Int} (h : a = b) : decide (a % 2 = 1) = decide (b % 2 = 1) := by
  subst h; rfl

theorem par_xor (A B C : Int) :
    decide ((A + B - 2 * C) % 2 = 1) = xor (decide (A % 2 = 1)) (decide (B % 2 = 1)) := by
  by_cases hA : A % 2 = 1 <;> by_cases hB : B % 2 = 1 <;> simp [hA, hB] <;> omega

theorem mulVec2_xor {n : Nat} (M : Fin n → Fin n → Int) (x y : Vec n) :
    mulVec2 M (xorVec x y) = xorVec (mulVec2 M x) (mulVec2 M y) := by
  funext k
  simp only [mulVec2, xorVec]
  have : fsum n (fun l => if xor (x l) (y l) then M k l else 0) =
      fsum n (fun l => if x l then M k l else 0) + fsum n (fun l => if y l then M k l else 0) -
        2 * fsum n (fun l => if (x l && y l) then M k l else 0) := by
    rw [← fsum_mul_left, ← fsum_add, ← fsum_sub]; exact fsum_congr (fun l => xor_ind _ _ _)
  exact (dec_congr this).trans (par_xor _ _ _)

theorem mulVec2_basis {n : Nat} (M : Fin n → Fin n → Int) (i k : Fin n) :
    mulVec2 M (basisVec i) k = decide (M k i % 2 = 1) := by
  simp only [mulVec2, basisVec]
  have : ∀ l, (if decide (l = i) = true then M k l else 0) = if l = i then M k l else 0 := by
    intro l; by_cases h : l = i <;> simp [h]
  exact dec_congr ((fsum_congr this).trans (fsum_delta _ _))

theorem mulVec2_zero {n : Nat} (M : Fin n → Fin n → Int) : mulVec2 M zeroVec = zeroVec := by
  funext k
  simp only [mulVec2, zeroVec]
  have : ∀ l : Fin n, (if false = true then M k l else 0) = 0 := fun l => rfl
  exact (dec_congr ((fsum_congr this).trans fsum_zero)).trans rfl

/-- `α e_i + β e_j`. -/
def cvec {n : Nat} (i j : Fin n) (α β : Bool) : Vec n :=
  xorVec (if α then basisVec i else zeroVec) (if β then basisVec j else zeroVec)

theorem mulVec2_cvec {n : Nat} (M : Fin n → Fin n → Int) (i j : Fin n) (α β : Bool)
    (k : Fin n) :
    mulVec2 M (cvec i j α β) k = xor (α && decide (M k i % 2 = 1)) (β && decide (M k j % 2 = 1)) := by
  unfold cvec
  rw [mulVec2_xor]
  simp only [xorVec]
  cases α <;> cases β <;> simp [mulVec2_basis, mulVec2_zero, zeroVec]

theorem par5 (A B C p q : Int) :
    decide ((A + p * B + q * C) % 2 = 1) =
      xor (decide (A % 2 = 1)) (xor (decide (B % 2 = 1) && decide (p % 2 = 1))
        (decide (C % 2 = 1) && decide (q % 2 = 1))) := by
  have h1 := Int.mul_emod p B 2
  have h2 := Int.mul_emod q C 2
  rcases Int.emod_two_eq p with hp | hp <;> rcases Int.emod_two_eq B with hB | hB <;>
    rcases Int.emod_two_eq q with hq | hq <;> rcases Int.emod_two_eq C with hC | hC <;>
    rcases Int.emod_two_eq A with hA | hA <;> simp only [hp, hB, hq, hC] at h1 h2 <;>
    simp [hp, hB, hq, hC, hA] <;> omega

theorem mulVec2_schur {n : Nat} (M : Fin n → Fin n → Int) (i j : Fin n) (x : Vec n) :
    mulVec2 (schur M i j) x =
      mulVec2 M (xorVec x (cvec i j (mulVec2 M x j) (mulVec2 M x i))) := by
  rw [mulVec2_xor]
  funext k
  simp only [xorVec]
  rw [mulVec2_cvec]
  simp only [mulVec2]
  have : fsum n (fun l => if x l then schur M i j k l else 0) =
      fsum n (fun l => if x l then M k l else 0) +
        M k i * fsum n (fun l => if x l then M j l else 0) +
        M k j * fsum n (fun l => if x l then M i l else 0) := by
    rw [← fsum_mul_left, ← fsum_mul_left, ← fsum_add, ← fsum_add]
    apply fsum_congr; intro l; unfold schur
    split
    · int_ring
    · simp
  rw [dec_congr this, par5]
  all_goals (cases decide (M k i % 2 = 1) <;> cases decide (M k j % 2 = 1) <;>
    cases decide (fsum n (fun l => if x l then M j l else 0) % 2 = 1) <;>
    cases decide (fsum n (fun l => if x l then M i l else 0) % 2 = 1) <;> rfl)

/-- **Kernel count of the Schur complement**: `|ker M'| = 4 |ker M|`. -/
theorem kerCount_schur {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (i j : Fin n)
    (hij : M i j % 2 = 1) : kerCount (schur M i j) = 4 * kerCount M := by
  have hji : M j i % 2 = 1 := by have := hM.2 i j; omega
  let g : Bool → Bool → Vec n → Int := fun α β x =>
    if α = mulVec2 M x j ∧ β = mulVec2 M x i then
      (if isZeroVec (mulVec2 M (xorVec x (cvec i j α β))) then 1 else 0) else 0
  have hpt : ∀ x, (if isZeroVec (mulVec2 (schur M i j) x) then (1 : Int) else 0) =
      g false false x + g false true x + g true false x + g true true x := by
    intro x
    rw [mulVec2_schur]
    simp only [g]
    generalize mulVec2 M x j = b
    generalize mulVec2 M x i = a
    cases a <;> cases b <;> simp
  have hg : ∀ α β, sumVecs (g α β) = kerCount M := by
    intro α β
    rw [← sumVecs_xor_shift (cvec i j α β)]
    unfold kerCount
    apply sumVecs_congr; intro y
    simp only [g]
    rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
    have e1 : decide (M j j % 2 = 1) = false := by simp [hM.1 j]
    have e2 : decide (M i i % 2 = 1) = false := by simp [hM.1 i]
    have e3 : decide (M j i % 2 = 1) = true := by simp [hji]
    have e4 : decide (M i j % 2 = 1) = true := by simp [hij]
    simp only [mulVec2_xor]
    simp only [xorVec, mulVec2_cvec, e1, e2, e3, e4]
    by_cases hz : isZeroVec (mulVec2 M y) = true
    · have h0 := (isZeroVec_true_iff _).1 hz
      rw [if_pos hz]
      simp only [h0, zeroVec]
      cases α <;> cases β <;> simp
    · rw [if_neg hz]
      split <;> rfl
  unfold kerCount
  rw [sumVecs_congr hpt, sumVecs_add, sumVecs_add, sumVecs_add, hg, hg, hg, hg]
  unfold kerCount; omega

theorem kerCount_le {n : Nat} (M : Fin n → Fin n → Int) : kerCount M ≤ (2 : Int) ^ n := by
  unfold kerCount
  have := sumVecs_mono (fun x => show (if isZeroVec (mulVec2 M x) then (1 : Int) else 0) ≤ 1 by
    split <;> decide)
  rw [sumVecs_const, Int.mul_one] at this; exact this

theorem pow_two_mul (r : Nat) : (2 : Int) ^ (2 * (r + 1)) = 4 * (2 : Int) ^ (2 * r) := by
  rw [show 2 * (r + 1) = 2 * r + 2 by omega, Int.pow_succ, Int.pow_succ]; int_ring

/-- An odd principal `2r`-Pfaffian forces `rank ≥ 2r`. -/
theorem rank_of_pf : ∀ (r : Nat) {n : Nat} (M : Fin n → Fin n → Int), Alt2 M →
    ∀ (I : List (Fin n)), I.Nodup → I.length = 2 * r → pf2 M I % 2 = 1 → RankGe M (2 * r)
  | 0, n, M, _, _, _, _, _ => by
    unfold RankGe; have := kerCount_le M; simp only [Nat.mul_zero, Int.pow_zero, Int.one_mul]
    exact this
  | r + 1, n, M, hM, I, hnd, hlen, hodd => by
    match I, hnd, hlen, hodd with
    | i :: rest, hnd, hlen, hodd =>
      simp only [List.length_cons] at hlen
      -- some pivot `M i j` is odd
      have hpiv : ∃ j ∈ rest, M i j % 2 = 1 := by
        apply Classical.byContradiction; intro hno
        rw [pf2_cons] at hodd
        have := lsum_even rest (fun j => M i j * pf2 M (rest.erase j)) (fun j hj => by
          apply two_dvd_mul_of_left
          have : ¬ M i j % 2 = 1 := fun h => hno ⟨j, hj, h⟩
          omega)
        omega
      obtain ⟨j, hj, hijo⟩ := hpiv
      have hnd' := hnd
      rw [List.nodup_cons] at hnd'
      obtain ⟨hir, hr⟩ := hnd'
      have hne : i ≠ j := ne_of_mem_not_mem hj hir
      have h1 := pf_front2 M hM i j rest hnd hj
      have h2 := pf_schur M hM i j hijo hne _ (rest.erase j) (Nat.le_refl _) (hr.erase j)
        (fun h => hir (List.mem_of_mem_erase h)) (fun h => (mem_erase_ne hr h).1 rfl)
      have hlen' : (rest.erase j).length = 2 * r := by
        rw [List.length_erase_of_mem hj]; omega
      have ih := rank_of_pf r (schur M i j) (schur_alt M hM i j) (rest.erase j) (hr.erase j)
        hlen' (by omega)
      unfold RankGe at ih ⊢
      rw [kerCount_schur M hM i j hijo] at ih
      rw [pow_two_mul]
      have e : (2 : Int) ^ (2 * r) * (4 * kerCount M) = 4 * (2 : Int) ^ (2 * r) * kerCount M := by
        int_ring
      omega

theorem kerCount_all {n : Nat} (M : Fin n → Fin n → Int) (h : ∀ k l, M k l % 2 = 0) :
    kerCount M = (2 : Int) ^ n := by
  unfold kerCount
  have : ∀ x, (if isZeroVec (mulVec2 M x) then (1 : Int) else 0) = 1 := by
    intro x
    have hz : mulVec2 M x = zeroVec := by
      funext k
      simp only [mulVec2, zeroVec]
      have := fsum_dvd 2 (fun l => if x l then M k l else 0) (fun l => by
        dsimp only
        split
        · exact Int.dvd_of_emod_eq_zero (h k l)
        · exact Int.dvd_zero 2)
      simp only [decide_eq_false_iff_not]; omega
    rw [if_pos ((isZeroVec_true_iff _).2 hz)]
  rw [sumVecs_congr this, sumVecs_const, Int.mul_one]

/-- `rank ≥ 2r` gives an odd principal `2r`-Pfaffian. -/
theorem pf_of_rank : ∀ (r : Nat) {n : Nat} (M : Fin n → Fin n → Int), Alt2 M →
    RankGe M (2 * r) → ∃ I : List (Fin n), I.Nodup ∧ I.length = 2 * r ∧ pf2 M I % 2 = 1
  | 0, n, M, _, _ => ⟨[], List.nodup_nil, rfl, rfl⟩
  | r + 1, n, M, hM, hrk => by
    have hex : ∃ i j, M i j % 2 = 1 := by
      apply Classical.byContradiction; intro hno
      have hall : ∀ k l, M k l % 2 = 0 := fun k l => by
        have : ¬ M k l % 2 = 1 := fun h => hno ⟨k, l, h⟩
        omega
      unfold RankGe at hrk
      rw [kerCount_all M hall, pow_two_mul] at hrk
      have := two_pow_pos n
      have := two_pow_pos (2 * r)
      have : (2 : Int) ^ n ≤ (2 : Int) ^ (2 * r) * (2 : Int) ^ n := by
        have h := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (2 : Int) ^ (2 * r) by omega)
          (Int.le_of_lt (two_pow_pos n))
        rw [Int.one_mul] at h; exact h
      have e : 4 * (2 : Int) ^ (2 * r) * (2 : Int) ^ n =
          4 * ((2 : Int) ^ (2 * r) * (2 : Int) ^ n) := by int_ring
      omega
    obtain ⟨i, j, hij⟩ := hex
    have hne : i ≠ j := fun e => by rw [e] at hij; have := hM.1 j; omega
    have hS := schur_alt M hM i j
    have hrk' : RankGe (schur M i j) (2 * r) := by
      unfold RankGe at hrk ⊢
      rw [kerCount_schur M hM i j hij]
      rw [pow_two_mul] at hrk
      have e : (2 : Int) ^ (2 * r) * (4 * kerCount M) = 4 * (2 : Int) ^ (2 * r) * kerCount M := by
        int_ring
      omega
    obtain ⟨X, hX, hlen, hodd⟩ := pf_of_rank r (schur M i j) hS hrk'
    have hiX : i ∉ X := fun h => by
      have := pf_zero_row _ i (schur_row_i M hM i j hij) (schur_col_i M hM i j hij) _ X
        (Nat.le_refl _) h
      omega
    have hjX : j ∉ X := fun h => by
      have := pf_zero_row _ j (schur_row_j M hM i j hij) (schur_col_j M hM i j hij) _ X
        (Nat.le_refl _) h
      omega
    refine ⟨i :: j :: X, ?_, by simp [hlen]; omega, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      exact ⟨fun h => by
        rcases List.mem_cons.mp h with h | h
        · exact hne h
        · exact hiX h, hjX, hX⟩
    · have := pf_schur M hM i j hij hne _ X (Nat.le_refl _) hX hiX hjX
      omega

/-- **Principal-Pfaffian characterization of alternating rank** over `F₂`: an alternating matrix
    has rank at least `2r` exactly when some principal `2r × 2r` Pfaffian is odd. -/
theorem alternating_rank_pfaffian {n : Nat} (M : Fin n → Fin n → Int) (hM : Alt2 M) (r : Nat) :
    RankGe M (2 * r) ↔ ∃ I : List (Fin n), I.Nodup ∧ I.length = 2 * r ∧ pf2 M I % 2 = 1 :=
  ⟨pf_of_rank r M hM, fun ⟨I, hI, hlen, hodd⟩ => rank_of_pf r M hM I hI hlen hodd⟩

/-- **(8.1), rank form.** For an alternating matrix field whose entries have degree at most `a`
    in `z` (`a = 2` for (7.1)), if `rank M(z) ≥ 2r` somewhere then
    `P_z[rank M(z) ≥ 2r] ≥ 2^{-ar}`. -/
theorem rank_propagation_alt {d n a r : Nat} (M : Vec d → Fin n → Fin n → Int)
    (hM : ∀ i j, DegLe a (fun z => M z i j)) (halt : ∀ z, Alt2 (M z))
    (h0 : ∃ z, (2 : Int) ^ (2 * r) * kerCount (M z) ≤ (2 : Int) ^ n) :
    (2 : Int) ^ d ≤ (2 : Int) ^ (a * r) *
      sumVecs (fun z => if (2 : Int) ^ (2 * r) * kerCount (M z) ≤ (2 : Int) ^ n then 1 else 0) := by
  obtain ⟨z0, hz0⟩ := h0
  obtain ⟨I, hI, hlen, hodd⟩ := pf_of_rank r (M z0) (halt z0) hz0
  have h := rank_propagation M hM I hlen ⟨z0, hodd⟩
  have hle : oddCount (fun z => pf2 (M z) I) ≤
      sumVecs (fun z => if (2 : Int) ^ (2 * r) * kerCount (M z) ≤ (2 : Int) ^ n then 1 else 0) := by
    unfold oddCount
    apply sumVecs_mono; intro z
    by_cases hp : pf2 (M z) I % 2 = 1
    · rw [if_pos hp, if_pos (show (2 : Int) ^ (2 * r) * kerCount (M z) ≤ (2 : Int) ^ n from
        rank_of_pf r (M z) (halt z) I hI hlen hp)]
      exact Int.le_refl 1
    · rw [if_neg hp]; split <;> decide
  have := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt (two_pow_pos (a * r)))
  omega

/-! ### 9.30 Nonzero curvature forces energy variance ((8.3)) -/

theorem sq_nonneg' (g : Int) : 0 ≤ g * g := by
  rcases Int.le_total 0 g with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -g by omega) (show 0 ≤ -g by omega)
    rw [Int.neg_mul_neg] at this; exact this

theorem sq_ge_one_of_odd (g : Int) (h : g % 2 = 1) : 1 ≤ g * g := by
  rcases Int.lt_or_gt_of_ne (show g ≠ 0 by intro e; rw [e] at h; simp at h) with hg | hg
  · have := Int.mul_pos (show 0 < -g by omega) (show 0 < -g by omega)
    rw [Int.neg_mul_neg] at this; omega
  · have := Int.mul_pos hg hg; omega

theorem oddCount_le_sq {m : Nat} (g : Vec m → Int) :
    oddCount g ≤ sumVecs (fun x => g x * g x) := by
  unfold oddCount
  apply sumVecs_mono; intro x
  by_cases h : g x % 2 = 1
  · rw [if_pos h]; exact sq_ge_one_of_odd _ h
  · rw [if_neg h]; exact sq_nonneg' _

theorem sumVecs_xor_left {d : Nat} (z : Vec d) (f : Vec d → Int) :
    sumVecs (fun u => f (xorVec z u)) = sumVecs f := by
  rw [← sumVecs_xor_shift z f]
  apply sumVecs_congr; intro u; rw [xorVec_comm]

/-- `∑_z ∑_u (e(z+u) - e(z))² = 2 (L ∑ e² - (∑ e)²)`, i.e. `E_{z,u}(e_{z+u}-e_z)² = 2 Var`. -/
theorem pair_variance {d : Nat} (f : Vec d → Int) :
    sumVecs (fun z => sumVecs (fun u => (f (xorVec z u) - f z) * (f (xorVec z u) - f z))) =
      2 * ((2 : Int) ^ d * sumVecs (fun z => f z * f z) - sumVecs f * sumVecs f) := by
  have h1 : ∀ z, sumVecs (fun u => (f (xorVec z u) - f z) * (f (xorVec z u) - f z)) =
      sumVecs (fun w => f w * f w) + (2 : Int) ^ d * (f z * f z) - 2 * (f z * sumVecs f) := by
    intro z
    have e : ∀ u, (f (xorVec z u) - f z) * (f (xorVec z u) - f z) =
        (f (xorVec z u) * f (xorVec z u) + f z * f z) - 2 * (f z * f (xorVec z u)) := by
      intro u
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f (xorVec z u)) (f z)]
      omega
    rw [sumVecs_congr e, sumVecs_sub, sumVecs_add, sumVecs_const (n := d) (f z * f z),
      sumVecs_mul_left 2 (fun u => f z * f (xorVec z u)),
      sumVecs_mul_left (f z) (fun u => f (xorVec z u)),
      sumVecs_xor_left z (fun w => f w * f w), sumVecs_xor_left z f]
  rw [sumVecs_congr h1, sumVecs_sub, sumVecs_add, sumVecs_const,
    sumVecs_mul_left ((2 : Int) ^ d) (fun z => f z * f z),
    sumVecs_mul_left 2 (fun z => f z * sumVecs f), sumVecs_mul_right f (sumVecs f)]
  omega

/-- Counting ordered pairs with differing parity: `∑_z ∑_u [c(z+u) ≢ c(z)] = 2A(L-A)`. -/
theorem pair_parity_count {d : Nat} (c : Vec d → Int) :
    sumVecs (fun z => sumVecs (fun u => if (c (xorVec z u) - c z) % 2 = 0 then 0 else 1)) =
      2 * (oddCount c * ((2 : Int) ^ d - oddCount c)) := by
  let a : Vec d → Int := fun z => if c z % 2 = 1 then 1 else 0
  have hpt : ∀ z u, (if (c (xorVec z u) - c z) % 2 = 0 then (0 : Int) else 1) =
      a (xorVec z u) + a z - 2 * (a z * a (xorVec z u)) := by
    intro z u
    simp only [a]
    by_cases h1 : c (xorVec z u) % 2 = 1 <;> by_cases h2 : c z % 2 = 1
    · rw [if_pos h1, if_pos h2, if_pos (show (c (xorVec z u) - c z) % 2 = 0 by omega)]; decide
    · rw [if_pos h1, if_neg h2, if_neg (show ¬ (c (xorVec z u) - c z) % 2 = 0 by omega)]; decide
    · rw [if_neg h1, if_pos h2, if_neg (show ¬ (c (xorVec z u) - c z) % 2 = 0 by omega)]; decide
    · rw [if_neg h1, if_neg h2, if_pos (show (c (xorVec z u) - c z) % 2 = 0 by omega)]; decide
  have hz : ∀ z, sumVecs (fun u => if (c (xorVec z u) - c z) % 2 = 0 then (0 : Int) else 1) =
      sumVecs a + (2 : Int) ^ d * a z - 2 * (a z * sumVecs a) := by
    intro z
    rw [sumVecs_congr (hpt z), sumVecs_sub, sumVecs_add,
      sumVecs_mul_left 2 (fun u => a z * a (xorVec z u)),
      sumVecs_mul_left (a z) (fun u => a (xorVec z u)), sumVecs_xor_left z a, sumVecs_const]
  rw [sumVecs_congr hz, sumVecs_sub, sumVecs_add, sumVecs_const,
    sumVecs_mul_left ((2 : Int) ^ d) a, sumVecs_mul_left 2 (fun z => a z * sumVecs a),
    sumVecs_mul_right a (sumVecs a)]
  have : sumVecs a = oddCount c := rfl
  rw [this, Int.mul_sub, Int.mul_comm (oddCount c) ((2 : Int) ^ d)]
  omega

theorem oddCount_add_one {d : Nat} (c : Vec d → Int) :
    oddCount (fun z => c z + 1) = (2 : Int) ^ d - oddCount c := by
  unfold oddCount
  rw [← Int.mul_one ((2 : Int) ^ d), ← sumVecs_const (n := d) 1, ← sumVecs_sub]
  apply sumVecs_congr; intro z
  by_cases h : c z % 2 = 1
  · rw [if_pos h, if_neg (show ¬ (c z + 1) % 2 = 1 by omega)]; rfl
  · rw [if_neg h, if_pos (show (c z + 1) % 2 = 1 by omega)]; rfl

/-- A degree-`≤ 2` function with an odd second difference has odd-weight between `L/4` and `3L/4`. -/
theorem quadratic_weight_window {d : Nat} (c : Vec d → Int) (hc : DegLe 2 c)
    (hK : ∃ u v z, diffs [u, v] c z % 2 ≠ 0) :
    (2 : Int) ^ d ≤ 4 * oddCount c ∧ (2 : Int) ^ d ≤ 4 * ((2 : Int) ^ d - oddCount c) := by
  obtain ⟨u, v, z, hz⟩ := hK
  constructor
  · have hex : ∃ b, c b % 2 = 1 := by
      apply Classical.byContradiction; intro hno
      have h0 : DegLe 1 c := degLe_congr (f := fun _ => (0 : Int)) (g := c) (fun x => by
        have : ¬ c x % 2 = 1 := fun h => hno ⟨x, h⟩
        show (0 - c x) % 2 = 0
        omega) degLe_zero_fn
      exact hz (h0 [u, v] rfl z)
    have := rm_min_distance 2 c hc hex
    exact this
  · have hex : ∃ b, (c b + 1) % 2 = 1 := by
      apply Classical.byContradiction; intro hno
      have h0 : DegLe 1 c := degLe_congr (f := fun _ => (1 : Int)) (g := c) (fun x => by
        have : ¬ (c x + 1) % 2 = 1 := fun h => hno ⟨x, h⟩
        show (1 - c x) % 2 = 0
        omega) (degLe_const 1)
      exact hz (h0 [u, v] rfl z)
    have hdeg : DegLe 2 (fun z => c z + 1) := degLe_add hc (degLe_const 1)
    have := rm_min_distance 2 (fun z => c z + 1) hdeg hex
    rw [oddCount_add_one] at this
    exact this

theorem expand_prod (k A B L : Int) :
    (k * A - L) * (k * B - L) = k * k * (A * B) - k * (A * L) - k * (B * L) + L * L := by
  int_ring

/-- **(8.3) Nonzero curvature forces energy variance.** Let `M(z)` be the matrix field (entries of
    degree `≤ 2` in the transverse point `z`) and `e_z(j)` the local energies on the `q = 2^m`
    local positions, whose parity is quadratic in `j` (Theorem 3.2 gives this for `k ≥ 4`), and
    determined by `M(z)`: different matrices give different parity quadratics. If the curvature
    (some second transverse difference of an entry) is nonzero, then
    `V_H = ∑_j Var_z(e_z(j)) ≥ 3q/64`, written without division as
    `3 q L² ≤ 64 ∑_j (L ∑_z e_z(j)² - (∑_z e_z(j))²)` with `L = 2^d`. -/
theorem curvature_variance {d m n : Nat} (M : Vec d → Fin n → Fin n → Int)
    (e : Vec d → Vec m → Int)
    (hM : ∀ i j, DegLe 2 (fun z => M z i j)) (he : ∀ z, DegLe 2 (e z))
    (hlink : ∀ z z', (∃ i j, (M z i j - M z' i j) % 2 ≠ 0) → ∃ x, (e z x - e z' x) % 2 ≠ 0)
    (hK : ∃ i j, ∃ u v z, diffs [u, v] (fun z => M z i j) z % 2 ≠ 0) :
    3 * (2 : Int) ^ m * (2 : Int) ^ d * (2 : Int) ^ d ≤
      64 * sumVecs (fun x => (2 : Int) ^ d * sumVecs (fun z => e z x * e z x) -
        sumVecs (fun z => e z x) * sumVecs (fun z => e z x)) := by
  obtain ⟨i0, j0, hK⟩ := hK
  let c : Vec d → Int := fun z => M z i0 j0
  have hwin := quadratic_weight_window c (hM i0 j0) hK
  -- per pair: 4 ∑_x (Δe)² ≥ q [c(z+u) ≢ c(z)]
  have hpair : ∀ z u, (2 : Int) ^ m * (if (c (xorVec z u) - c z) % 2 = 0 then 0 else 1) ≤
      4 * sumVecs (fun x => (e (xorVec z u) x - e z x) * (e (xorVec z u) x - e z x)) := by
    intro z u
    by_cases h : (c (xorVec z u) - c z) % 2 = 0
    · rw [if_pos h, Int.mul_zero]
      have := sumVecs_mono (fun x => sq_nonneg' (e (xorVec z u) x - e z x))
      rw [sumVecs_const, Int.mul_zero] at this; omega
    · rw [if_neg h, Int.mul_one]
      obtain ⟨x0, hx0⟩ := hlink (xorVec z u) z ⟨i0, j0, h⟩
      have hdeg : DegLe 2 (fun x => e (xorVec z u) x - e z x) :=
        degLe_congr (fun x => by omega) (degLe_add (he (xorVec z u)) (he z))
      have hrm := rm_min_distance 2 (fun x => e (xorVec z u) x - e z x) hdeg ⟨x0, by show (e (xorVec z u) x0 - e z x0) % 2 = 1; omega⟩
      have hsq := oddCount_le_sq (fun x => e (xorVec z u) x - e z x)
      have e4 : (2 : Int) ^ 2 = 4 := rfl
      rw [e4] at hrm
      omega
  -- sum over pairs
  have hA := sumVecs_mono (fun z => sumVecs_mono (fun u => hpair z u))
  simp only [sumVecs_mul_left] at hA
  rw [pair_parity_count c] at hA
  have hr : sumVecs (fun z => sumVecs (fun u => sumVecs (fun x =>
        (e (xorVec z u) x - e z x) * (e (xorVec z u) x - e z x)))) =
      2 * sumVecs (fun x => (2 : Int) ^ d * sumVecs (fun z => e z x * e z x) -
        sumVecs (fun z => e z x) * sumVecs (fun z => e z x)) := by
    rw [← sumVecs_mul_left, sumVecs_congr (fun x => (pair_variance (fun z => e z x)).symm)]
    have hsw : ∀ z, sumVecs (fun u => sumVecs (fun x =>
        (e (xorVec z u) x - e z x) * (e (xorVec z u) x - e z x))) =
        sumVecs (fun x => sumVecs (fun u =>
        (e (xorVec z u) x - e z x) * (e (xorVec z u) x - e z x))) := fun z =>
      sumVecs_swap (fun u x => (e (xorVec z u) x - e z x) * (e (xorVec z u) x - e z x))
    rw [sumVecs_congr hsw]
    exact sumVecs_swap (fun z x => sumVecs (fun u =>
        (e (xorVec z u) x - e z x) * (e (xorVec z u) x - e z x)))
  rw [hr] at hA
  -- arithmetic
  generalize sumVecs (fun x => (2 : Int) ^ d * sumVecs (fun z => e z x * e z x) -
        sumVecs (fun z => e z x) * sumVecs (fun z => e z x)) = S at hA ⊢
  generalize oddCount c = A at hA hwin
  generalize (2 : Int) ^ d = L at hA hwin ⊢
  have hq0 : 0 ≤ (2 : Int) ^ m := Int.le_of_lt (two_pow_pos m)
  generalize (2 : Int) ^ m = q at hA hq0 ⊢
  generalize hB : L - A = B at hA hwin
  obtain ⟨hw1, hw2⟩ := hwin
  have hprod := Int.mul_nonneg (show 0 ≤ 4 * A - L by omega) (show 0 ≤ 4 * B - L by omega)
  rw [expand_prod] at hprod
  have hsum : A * L + B * L = L * L := by
    rw [← Int.add_mul, show A + B = L by omega]
  have h3 : 3 * (L * L) ≤ 16 * (A * B) := by omega
  have h4 := Int.mul_le_mul_of_nonneg_left h3 hq0
  rw [Int.mul_left_comm q 3, Int.mul_left_comm q 16] at h4
  rw [Int.mul_left_comm q 2] at hA
  rw [Int.mul_assoc, Int.mul_assoc]
  omega

theorem reassoc1 (k q L2 : Int) : k * q * (L2 * L2) = k * (L2 * (q * L2)) := by int_ring
theorem reassoc2 (k L S : Int) : k * L * L * S = k * (L * L * S) := by int_ring

/-- **Theorem 8.3, corollary.** With the hypotheses of (8.3) and of block conservation, nonzero
    curvature forces squared block activity `∑_j ∑_{w ≠ 0} C_j(w)² ≥ 48 q`; with
    `G_j(w) = L² C_j(w)` this reads `∑_j ∑_{w≠0} G_j(w)² ≥ 48 q L⁴`. -/
theorem curvature_block_activity {d m n : Nat} (V : Vec d → Vec m → Int) (q2 : Int)
    (hloc : ∀ z, sumVecs (fun j => V z j * V z j) = q2 * q2) (e : Vec d → Vec m → Int)
    (hVe : ∀ z j, V z j * V z j = 4 + 32 * e z j) (M : Vec d → Fin n → Fin n → Int)
    (hM : ∀ i j, DegLe 2 (fun z => M z i j)) (he : ∀ z, DegLe 2 (e z))
    (hlink : ∀ z z', (∃ i j, (M z i j - M z' i j) % 2 ≠ 0) → ∃ x, (e z x - e z' x) % 2 ≠ 0)
    (hK : ∃ i j, ∃ u v z, diffs [u, v] (fun z => M z i j) z % 2 ≠ 0) :
    48 * (2 : Int) ^ m * ((2 : Int) ^ d * (2 : Int) ^ d * ((2 : Int) ^ d * (2 : Int) ^ d)) ≤
    sumVecs (fun j => sumVecs (fun w => if isZeroVec w then 0 else
        sumVecs (fun ξ => walsh (fun z => V z j) ξ * walsh (fun z => V z j) (xorVec ξ w)) *
        sumVecs (fun ξ => walsh (fun z => V z j) ξ * walsh (fun z => V z j) (xorVec ξ w)))) := by
  rw [(block_conservation V q2 hloc e hVe).2]
  have h := curvature_variance M e hM he hlink hK
  generalize sumVecs (fun j => (2 : Int) ^ d * sumVecs (fun z => e z j * e z j) -
          sumVecs (fun z => e z j) * sumVecs (fun z => e z j)) = S at h ⊢
  rw [reassoc2]
  rw [Int.mul_assoc (3 * (2 : Int) ^ m), Int.mul_assoc] at h
  have hL0 : 0 ≤ (2 : Int) ^ d * (2 : Int) ^ d :=
    Int.mul_nonneg (Int.le_of_lt (two_pow_pos d)) (Int.le_of_lt (two_pow_pos d))
  generalize (2 : Int) ^ d * (2 : Int) ^ d = L2 at hL0 h ⊢
  rw [reassoc1]
  have h2 := Int.mul_le_mul_of_nonneg_left h hL0
  rw [Int.mul_left_comm L2 3, Int.mul_left_comm L2 64] at h2
  omega

/-! ### 9.31 Averaging the lifted energy bound over parallel flats (Theorem 12.2, `p = 2` form) -/

theorem energy_regroup (s B u v : Int) :
    8 * s * (B - 2 * s) * u + 4 * s * (B - s) * v =
      4 * s * (B - 3 * s) * u + 4 * s * (B - s) * (u + v) := by int_ring

theorem energy_scale (L s B u v : Int) :
    L * (32 * s) * (2 * (B - 2 * s) * u + (B - s) * v) =
      8 * (L * (4 * s * (B - 3 * s) * u + 4 * s * (B - s) * (u + v))) := by int_ring

/-- **Theorem 12.2, averaged form.** Split the frequency space into `2^c` parallel `d`-flats, written
    in coordinates `a = (y, x)` (`y` names the flat, `x` the point in it). Suppose every flat carries
    the hypotheses of `lifted_rank_energy` with a Smith profile `(u_y, v_y)` dominating `(u, v)`:
    `u ≤ u_y` and `u + v ≤ u_y + v_y`. With `d = k + 5` (flats of size `32 s`, `s = 2^k`) the mean
    deficit `E = 2^{-(c+d)} ∑_a (B² - W(a)²)` satisfies `E ≥ (B - 2s) u / 4 + (B - s) v / 8`. -/
theorem lifted_energy_average {c d n p : Nat} (k : Nat) (hd : d = k + 5) (hp : 1 ≤ p)
    (s B t : Int) (hs : s = (2 : Int) ^ k) (hB : B = s * t) (ht : t % 4 = 1) (h3 : 3 * s ≤ B)
    (τ r W : Vec c → Vec d → Int) (hτ : ∀ y x, τ y x = 1 ∨ τ y x = -1)
    (hW : ∀ y x, W y x = s * (t * τ y x + 4 * r y x)) (hcap : ∀ y x, -B ≤ W y x ∧ W y x ≤ B)
    (φ : Vec c → Vec d → Fin n → Int) (M : Vec c → Fin n → Fin n → Int)
    (hM : ∀ y i j, (2 : Int) ^ p ∣ M y i j - sumVecs (fun x => r y x * φ y x i * φ y x j))
    (u v : Nat) (hS : ∀ y, ∃ u' v' : Nat, u ≤ u' ∧ u + v ≤ u' + v' ∧ SmithProfile p n (M y) u' v') :
    (2 : Int) ^ c * (2 : Int) ^ d * (2 * (B - 2 * s) * u + (B - s) * v) ≤
      8 * sumVecs (fun y => sumVecs (fun x => B * B - W y x * W y x)) := by
  have hs0 : 0 < s := by rw [hs]; exact two_pow_pos k
  have hper : ∀ y, 4 * s * (B - 3 * s) * u + 4 * s * (B - s) * ((u : Int) + v) ≤
      sumVecs (fun x => B * B - W y x * W y x) := by
    intro y
    obtain ⟨u', v', hu, huv, hSy⟩ := hS y
    have E := lifted_rank_energy hp s B t hs0 hB ht h3 (τ y) (r y) (W y) (hτ y) (hW y) (hcap y)
      (φ y) (M y) (hM y) u' v' hSy
    rw [energy_regroup] at E
    have c1 : 0 ≤ 4 * s * (B - 3 * s) := Int.mul_nonneg (by omega) (by omega)
    have c2 : 0 ≤ 4 * s * (B - s) := Int.mul_nonneg (by omega) (by omega)
    have m1 := Int.mul_le_mul_of_nonneg_left (show (u : Int) ≤ (u' : Int) by omega) c1
    have m2 := Int.mul_le_mul_of_nonneg_left
      (show (u : Int) + v ≤ (u' : Int) + v' by omega) c2
    omega
  have hsum := sumVecs_mono hper
  rw [sumVecs_const] at hsum
  have hL : (2 : Int) ^ d = 32 * s := by
    rw [hd, hs, int_pow_add, Int.mul_comm]; rfl
  rw [hL, energy_scale]
  have hc0 : 0 ≤ (2 : Int) ^ c := Int.le_of_lt (two_pow_pos c)
  omega

/-! ### 9.32 Existence of the Smith profile over `Z/2^p` -/

def Inv2 {n : Nat} (p : Nat) (P P' : Fin n → Fin n → Int) : Prop :=
  (∀ i j, (2 : Int) ^ p ∣ matMul P P' i j - (if i = j then 1 else 0)) ∧
  (∀ i j, (2 : Int) ^ p ∣ matMul P' P i j - (if i = j then 1 else 0))

/-- `A ≡ P M Q (mod 2^p)` with `P, Q` invertible modulo `2^p`. -/
def SEquiv {n : Nat} (p : Nat) (M A : Fin n → Fin n → Int) : Prop :=
  ∃ P P' Q Q' : Fin n → Fin n → Int, Inv2 p P P' ∧ Inv2 p Q Q' ∧
    ∀ i j, (2 : Int) ^ p ∣ matMul (matMul P M) Q i j - A i j

theorem cg_trans {q a b c : Int} (h1 : q ∣ a - b) (h2 : q ∣ b - c) : q ∣ a - c := by
  have := Int.dvd_add h1 h2
  rwa [show a - b + (b - c) = a - c by omega] at this

theorem cg_of_eq {q a b : Int} (h : a = b) : q ∣ a - b := by
  rw [h, Int.sub_self]; exact Int.dvd_zero q

theorem matMul_assoc {a b c d : Nat} (X : Fin a → Fin b → Int) (Y : Fin b → Fin c → Int)
    (Z : Fin c → Fin d → Int) (i : Fin a) (j : Fin d) :
    matMul (matMul X Y) Z i j = matMul X (matMul Y Z) i j := by
  simp only [matMul]
  have h1 : ∀ l, fsum b (fun m => X i m * Y m l) * Z l j =
      fsum b (fun m => X i m * Y m l * Z l j) := fun l => (fsum_mul_right _ _).symm
  have h2 : ∀ m, X i m * fsum c (fun l => Y m l * Z l j) =
      fsum c (fun l => X i m * Y m l * Z l j) := by
    intro m; rw [← fsum_mul_left]; exact fsum_congr (fun l => by rw [Int.mul_assoc])
  rw [fsum_congr h1, fsum_congr h2]
  exact fsum_swap (fun l m => X i m * Y m l * Z l j)

theorem mm_congr_left {n : Nat} (p : Nat) (X X' Y : Fin n → Fin n → Int)
    (h : ∀ i j, (2 : Int) ^ p ∣ X i j - X' i j) (i j : Fin n) :
    (2 : Int) ^ p ∣ matMul X Y i j - matMul X' Y i j := by
  simp only [matMul]
  rw [← fsum_sub]
  apply fsum_dvd; intro l
  rw [← Int.sub_mul]; exact Int.dvd_trans (h i l) (Int.dvd_mul_right _ _)

theorem mm_congr_right {n : Nat} (p : Nat) (X Y Y' : Fin n → Fin n → Int)
    (h : ∀ i j, (2 : Int) ^ p ∣ Y i j - Y' i j) (i j : Fin n) :
    (2 : Int) ^ p ∣ matMul X Y i j - matMul X Y' i j := by
  simp only [matMul]
  rw [← fsum_sub]
  apply fsum_dvd; intro l
  rw [← Int.mul_sub]; exact Int.dvd_trans (h l j) (Int.dvd_mul_left _ _)

theorem mm_id_left {n : Nat} (X : Fin n → Fin n → Int) (i j : Fin n) :
    matMul (fun a b => if a = b then (1 : Int) else 0) X i j = X i j := by
  simp only [matMul]
  have : ∀ l, (if i = l then (1 : Int) else 0) * X l j = if l = i then X l j else 0 := by
    intro l; by_cases h : l = i
    · subst h; simp
    · rw [if_neg (fun e => h e.symm), if_neg h]; simp
  rw [fsum_congr this, fsum_delta]

theorem mm_id_right {n : Nat} (X : Fin n → Fin n → Int) (i j : Fin n) :
    matMul X (fun a b => if a = b then (1 : Int) else 0) i j = X i j := by
  simp only [matMul]
  have : ∀ l, X i l * (if l = j then (1 : Int) else 0) = if l = j then X i l else 0 := by
    intro l; by_cases h : l = j
    · subst h; simp
    · rw [if_neg h, if_neg h]; simp
  rw [fsum_congr this, fsum_delta]

theorem inv2_mul {n p : Nat} {R R' P P' : Fin n → Fin n → Int}
    (hR : Inv2 p R R') (hP : Inv2 p P P') : Inv2 p (matMul R P) (matMul P' R') := by
  constructor
  · intro i j
    rw [matMul_assoc]
    have h1 : ∀ k l, (2 : Int) ^ p ∣ matMul P (matMul P' R') k l - R' k l := by
      intro k l
      rw [← matMul_assoc]
      have := mm_congr_left p (matMul P P') (fun a b => if a = b then (1 : Int) else 0) R' hP.1 k l
      rw [mm_id_left] at this; exact this
    exact cg_trans (mm_congr_right p R _ _ h1 i j) (hR.1 i j)
  · intro i j
    rw [matMul_assoc]
    have h1 : ∀ k l, (2 : Int) ^ p ∣ matMul R' (matMul R P) k l - P k l := by
      intro k l
      rw [← matMul_assoc]
      have := mm_congr_left p (matMul R' R) (fun a b => if a = b then (1 : Int) else 0) P hR.2 k l
      rw [mm_id_left] at this; exact this
    exact cg_trans (mm_congr_right p P' _ _ h1 i j) (hP.2 i j)

theorem sequiv_refl {n : Nat} (p : Nat) (M : Fin n → Fin n → Int) : SEquiv p M M := by
  have hI : Inv2 p (fun a b : Fin n => if a = b then (1 : Int) else 0)
      (fun a b : Fin n => if a = b then (1 : Int) else 0) :=
    ⟨fun i j => cg_of_eq (mm_id_left _ i j), fun i j => cg_of_eq (mm_id_left _ i j)⟩
  refine ⟨_, _, _, _, hI, hI, fun i j => ?_⟩
  rw [mm_id_right, mm_id_left, Int.sub_self]; exact Int.dvd_zero _

theorem sequiv_left {n p : Nat} {M A : Fin n → Fin n → Int} (hA : SEquiv p M A)
    {R R' : Fin n → Fin n → Int} (hR : Inv2 p R R') (B : Fin n → Fin n → Int)
    (hB : ∀ i j, B i j = matMul R A i j) : SEquiv p M B := by
  obtain ⟨P, P', Q, Q', hP, hQ, hPMQ⟩ := hA
  refine ⟨matMul R P, matMul P' R', Q, Q', inv2_mul hR hP, hQ, fun i j => ?_⟩
  have e1 : matMul (matMul R P) M = matMul R (matMul P M) :=
    funext fun k => funext fun l => matMul_assoc R P M k l
  rw [e1, matMul_assoc, hB]
  exact mm_congr_right p R _ _ hPMQ i j

theorem sequiv_right {n p : Nat} {M A : Fin n → Fin n → Int} (hA : SEquiv p M A)
    {S S' : Fin n → Fin n → Int} (hS : Inv2 p S S') (B : Fin n → Fin n → Int)
    (hB : ∀ i j, B i j = matMul A S i j) : SEquiv p M B := by
  obtain ⟨P, P', Q, Q', hP, hQ, hPMQ⟩ := hA
  refine ⟨P, P', matMul Q S, matMul S' Q', hP, inv2_mul hQ hS, fun i j => ?_⟩
  rw [← matMul_assoc, hB]
  exact mm_congr_left p _ _ S hPMQ i j

/- elementary matrices -/

def rowOpM {n : Nat} (k : Fin n) (g : Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => (if i = j then 1 else 0) + (if j = k then g i else 0)

theorem rowOp_mul {n : Nat} (k : Fin n) (g : Fin n → Int) (A : Fin n → Fin n → Int)
    (i j : Fin n) : matMul (rowOpM k g) A i j = A i j + g i * A k j := by
  simp only [matMul, rowOpM]
  have : ∀ l, ((if i = l then (1 : Int) else 0) + (if l = k then g i else 0)) * A l j =
      (if l = i then A l j else 0) + (if l = k then g i * A l j else 0) := by
    intro l
    by_cases h1 : l = i <;> by_cases h2 : l = k
    · rw [if_pos h1.symm, if_pos h1, if_pos h2, if_pos h2]; int_ring
    · rw [if_pos h1.symm, if_pos h1, if_neg h2, if_neg h2]; int_ring
    · rw [if_neg (fun e => h1 e.symm), if_neg h1, if_pos h2, if_pos h2]; int_ring
    · rw [if_neg (fun e => h1 e.symm), if_neg h1, if_neg h2, if_neg h2]; int_ring
  rw [fsum_congr this, fsum_add, fsum_delta, fsum_delta]

theorem rowOp_inv {n p : Nat} (k : Fin n) (g : Fin n → Int) (hg : g k = 0) :
    Inv2 p (rowOpM k g) (rowOpM k (fun i => -g i)) := by
  constructor
  · intro i j
    apply cg_of_eq
    rw [rowOp_mul]; simp only [rowOpM]
    by_cases h : j = k
    · subst h; simp [hg]; omega
    · have h' : ¬ k = j := fun e => h e.symm
      simp [h, h']
  · intro i j
    apply cg_of_eq
    rw [rowOp_mul]; simp only [rowOpM]
    by_cases h : j = k
    · subst h; simp [hg]; omega
    · have h' : ¬ k = j := fun e => h e.symm
      simp [h, h']

def colOpM {n : Nat} (k : Fin n) (h : Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => (if i = j then 1 else 0) + (if i = k then h j else 0)

theorem colOp_mul {n : Nat} (k : Fin n) (h : Fin n → Int) (A : Fin n → Fin n → Int)
    (i j : Fin n) : matMul A (colOpM k h) i j = A i j + A i k * h j := by
  simp only [matMul, colOpM]
  have : ∀ l, A i l * ((if l = j then (1 : Int) else 0) + (if l = k then h j else 0)) =
      (if l = j then A i l else 0) + (if l = k then A i l * h j else 0) := by
    intro l
    by_cases h1 : l = j <;> by_cases h2 : l = k
    · rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2]; int_ring
    · rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2]; int_ring
    · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2]; int_ring
    · rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]; int_ring
  rw [fsum_congr this, fsum_add, fsum_delta, fsum_delta]

theorem colOp_inv {n p : Nat} (k : Fin n) (h : Fin n → Int) (hh : h k = 0) :
    Inv2 p (colOpM k h) (colOpM k (fun j => -h j)) := by
  constructor
  · intro i j
    apply cg_of_eq
    rw [colOp_mul]; simp only [colOpM]
    by_cases hi : i = k
    · subst hi; simp [hh]; omega
    · simp [hi]
  · intro i j
    apply cg_of_eq
    rw [colOp_mul]; simp only [colOpM]
    by_cases hi : i = k
    · subst hi; simp [hh]; omega
    · simp [hi]

def scaleM {n : Nat} (k : Fin n) (w : Int) : Fin n → Fin n → Int :=
  fun i j => if i = j then (if i = k then w else 1) else 0

theorem scale_mul {n : Nat} (k : Fin n) (w : Int) (A : Fin n → Fin n → Int) (i j : Fin n) :
    matMul (scaleM k w) A i j = (if i = k then w else 1) * A i j := by
  simp only [matMul, scaleM]
  have : ∀ l, (if i = l then (if i = k then w else 1) else 0) * A l j =
      if l = i then (if i = k then w else 1) * A l j else 0 := by
    intro l; by_cases h : l = i
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun e => h e.symm), if_neg h]; simp
  rw [fsum_congr this, fsum_delta]

theorem scale_inv {n p : Nat} (k : Fin n) (w w' : Int) (hw : (2 : Int) ^ p ∣ w * w' - 1) :
    Inv2 p (scaleM k w) (scaleM k w') := by
  have hw' : (2 : Int) ^ p ∣ w' * w - 1 := by rw [Int.mul_comm]; exact hw
  constructor
  · intro i j
    rw [scale_mul]; simp only [scaleM]
    by_cases hij : i = j
    · subst hij; by_cases hk : i = k
      · simp [hk]; exact hw
      · simp [hk, Int.dvd_zero]
    · simp [hij, Int.dvd_zero]
  · intro i j
    rw [scale_mul]; simp only [scaleM]
    by_cases hij : i = j
    · subst hij; by_cases hk : i = k
      · simp [hk]; exact hw'
      · simp [hk, Int.dvd_zero]
    · simp [hij, Int.dvd_zero]

def swapF {n : Nat} (a b : Fin n) (i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem swapF_invol {n : Nat} (a b i : Fin n) : swapF a b (swapF a b i) = i := by
  unfold swapF
  by_cases h1 : i = a
  · subst h1
    by_cases h2 : b = i
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

def permM {n : Nat} (σ : Fin n → Fin n) : Fin n → Fin n → Int :=
  fun i j => if σ i = j then 1 else 0

theorem perm_mul_left {n : Nat} (σ : Fin n → Fin n) (A : Fin n → Fin n → Int) (i j : Fin n) :
    matMul (permM σ) A i j = A (σ i) j := by
  simp only [matMul, permM]
  have : ∀ l, (if σ i = l then (1 : Int) else 0) * A l j = if l = σ i then A l j else 0 := by
    intro l; by_cases h : l = σ i
    · subst h; simp
    · rw [if_neg (fun e => h e.symm), if_neg h]; simp
  rw [fsum_congr this, fsum_delta]

theorem perm_mul_right {n : Nat} (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i)
    (A : Fin n → Fin n → Int) (i j : Fin n) : matMul A (permM σ) i j = A i (σ j) := by
  simp only [matMul, permM]
  have : ∀ l, A i l * (if σ l = j then (1 : Int) else 0) = if l = σ j then A i l else 0 := by
    intro l; by_cases h : l = σ j
    · subst h; rw [hσ, if_pos rfl, if_pos rfl, Int.mul_one]
    · have : ¬ σ l = j := fun e => h (by rw [← e, hσ])
      rw [if_neg this, if_neg h, Int.mul_zero]
  rw [fsum_congr this, fsum_delta]

theorem perm_inv {n p : Nat} (σ : Fin n → Fin n) (hσ : ∀ i, σ (σ i) = i) :
    Inv2 p (permM σ) (permM σ) := by
  have h : ∀ i j, (2 : Int) ^ p ∣ matMul (permM σ) (permM σ) i j - (if i = j then 1 else 0) := by
    intro i j
    apply cg_of_eq
    rw [perm_mul_left]; simp only [permM, hσ]
  exact ⟨h, h⟩

/- elimination -/

theorem odd_inv (w : Int) (hw : w % 2 = 1) : ∀ p : Nat, ∃ w' : Int, (2 : Int) ^ p ∣ w * w' - 1
  | 0 => ⟨0, by rw [Int.pow_zero]; exact Int.one_dvd _⟩
  | p + 1 => by
    obtain ⟨w', t, ht⟩ := odd_inv w hw p
    by_cases htt : t % 2 = 0
    · refine ⟨w', t / 2, ?_⟩
      rw [ht, Int.pow_succ, Int.mul_assoc]
      congr 1; omega
    · refine ⟨w' + 2 ^ p, (t + w) / 2, ?_⟩
      have e : w * (w' + 2 ^ p) - 1 = (w * w' - 1) + 2 ^ p * w := by int_ring
      rw [e, ht, ← Int.mul_add, Int.pow_succ, Int.mul_assoc]
      congr 1; omega

theorem nat_min (P : Nat → Prop) : ∀ N, P N → ∃ m, P m ∧ ∀ m' < m, ¬ P m'
  | N, h => by
    by_cases hc : ∃ m' < N, P m'
    · obtain ⟨m', hm', hP⟩ := hc; exact nat_min P m' hP
    · exact ⟨N, h, fun m' hm' hP => hc ⟨m', hm', hP⟩⟩
termination_by N => N

theorem fin_ne_of_val {n : Nat} {a b : Fin n} (h : a.val ≠ b.val) : a ≠ b :=
  fun e => h (congrArg Fin.val e)

theorem swapF_fix {n : Nat} (a b i : Fin n) (ha : i ≠ a) (hb : i ≠ b) : swapF a b i = i := by
  unfold swapF; rw [if_neg ha, if_neg hb]

theorem swapF_left {n : Nat} (a b : Fin n) : swapF a b a = b := by
  unfold swapF; rw [if_pos rfl]

theorem swapF_ge {n : Nat} (a b i : Fin n) (k : Nat) (ha : k ≤ a.val) (hb : k ≤ b.val)
    (hi : k ≤ i.val) : k ≤ (swapF a b i).val := by
  unfold swapF
  by_cases h1 : i = a
  · rw [if_pos h1]; exact hb
  · rw [if_neg h1]
    by_cases h2 : i = b
    · rw [if_pos h2]; exact ha
    · rw [if_neg h2]; exact hi

theorem cancel_piv {q t x P : Int} (hx : t ∣ x) (ht : t ≠ 0) (hP : q ∣ P - t) :
    q ∣ x + -(x / t) * P := by
  obtain ⟨c, rfl⟩ := hx
  rw [Int.mul_ediv_cancel_left c ht]
  have : t * c + -c * P = -(c * (P - t)) := by int_ring
  rw [this]; exact Int.dvd_neg.mpr (Int.dvd_trans hP (Int.dvd_mul_left _ _))

def Stage {n : Nat} (p : Nat) (M : Fin n → Fin n → Int) (k : Nat) (e : Fin n → Nat)
    (A : Fin n → Fin n → Int) : Prop :=
  SEquiv p M A ∧
  (∀ i j : Fin n, (i.val < k ∨ j.val < k) →
      (2 : Int) ^ p ∣ A i j - (if i = j then (2 : Int) ^ e i else 0)) ∧
  (∀ i : Fin n, i.val < k → e i < p) ∧
  (∀ i j : Fin n, i.val ≤ j.val → j.val < k → e i ≤ e j) ∧
  (∀ i j l : Fin n, k ≤ i.val → k ≤ j.val → l.val < k → (2 : Int) ^ e l ∣ A i j)

theorem stage_step {n p : Nat} (M : Fin n → Fin n → Int) (k : Nat) (hk : k < n)
    (e : Fin n → Nat) (A : Fin n → Fin n → Int) (hS : Stage p M k e A)
    (hnz : ∃ i j : Fin n, k ≤ i.val ∧ k ≤ j.val ∧ ¬ (2 : Int) ^ p ∣ A i j) :
    ∃ e' A', Stage p M (k + 1) e' A' := by
  obtain ⟨hEq, hT, hP, hSo, hD⟩ := hS
  have hp1 : 1 ≤ p := by
    apply Classical.byContradiction; intro h
    obtain ⟨i, j, _, _, hn⟩ := hnz
    have : p = 0 := by omega
    subst this; exact hn (by rw [Int.pow_zero]; exact Int.one_dvd _)
  -- minimal valuation in the block
  have hPr : (fun m => ∃ i j : Fin n, k ≤ i.val ∧ k ≤ j.val ∧ ¬ (2 : Int) ^ (m + 1) ∣ A i j) (p - 1) := by
    obtain ⟨i, j, hi, hj, hn⟩ := hnz
    exact ⟨i, j, hi, hj, by rw [show p - 1 + 1 = p by omega]; exact hn⟩
  obtain ⟨e0, ⟨i0, j0, hi0, hj0, hndiv⟩, hmin⟩ := nat_min (fun m => ∃ i j : Fin n, k ≤ i.val ∧ k ≤ j.val ∧ ¬ (2 : Int) ^ (m + 1) ∣ A i j) (p - 1) hPr
  have he0p : e0 < p := by
    apply Classical.byContradiction; intro h
    exact hmin (p - 1) (by omega) hPr
  have hall : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → (2 : Int) ^ e0 ∣ A i j := by
    intro i j hi hj
    match e0, hmin with
    | 0, _ => rw [Int.pow_zero]; exact Int.one_dvd _
    | m + 1, hmin =>
      apply Classical.byContradiction; intro hn
      exact hmin m (by omega) ⟨i, j, hi, hj, hn⟩
  have hle : ∀ l : Fin n, l.val < k → e l ≤ e0 := by
    intro l hl
    apply Classical.byContradiction; intro h
    exact hndiv (Int.dvd_trans (two_pow_dvd_pow (show e0 + 1 ≤ e l by omega))
      (hD i0 j0 l hi0 hj0 hl))
  -- the pivot
  obtain ⟨w, hw⟩ := hall i0 j0 hi0 hj0
  have hwodd : w % 2 = 1 := by
    apply Classical.byContradiction; intro h
    apply hndiv
    exact ⟨w / 2, by rw [hw, Int.pow_succ, Int.mul_assoc]; congr 1; omega⟩
  obtain ⟨w', hww'⟩ := odd_inv w hwodd p
  have ht0 : (2 : Int) ^ e0 ≠ 0 := by have := two_pow_pos e0; omega
  -- the operations
  let kk : Fin n := ⟨k, hk⟩
  have hkkv : kk.val = k := rfl
  let σr := swapF kk i0
  let σc := swapF kk j0
  let A2 : Fin n → Fin n → Int := fun i j => A (σr i) (σc j)
  let A3 : Fin n → Fin n → Int := fun i j => (if i = kk then w' else 1) * A2 i j
  let g : Fin n → Int := fun i => if k < i.val then -(A3 i kk / 2 ^ e0) else 0
  let A4 : Fin n → Fin n → Int := fun i j => A3 i j + g i * A3 kk j
  let h : Fin n → Int := fun j => if k < j.val then -(A4 kk j / 2 ^ e0) else 0
  let A5 : Fin n → Fin n → Int := fun i j => A4 i j + A4 i kk * h j
  have E1 : SEquiv p M (fun i j => A (σr i) j) :=
    sequiv_left hEq (perm_inv σr (swapF_invol kk i0)) _
      (fun i j => (perm_mul_left σr A i j).symm)
  have E2 : SEquiv p M A2 :=
    sequiv_right E1 (perm_inv σc (swapF_invol kk j0)) _
      (fun i j => (perm_mul_right σc (swapF_invol kk j0) (fun i j => A (σr i) j) i j).symm)
  have E3 : SEquiv p M A3 :=
    sequiv_left E2 (scale_inv kk w' w (by rw [Int.mul_comm]; exact hww')) _
      (fun i j => (scale_mul kk w' A2 i j).symm)
  have hg0 : g kk = 0 := by
    show (if k < k then -(A3 kk kk / 2 ^ e0) else 0) = 0
    rw [if_neg (Nat.lt_irrefl k)]
  have hh0 : h kk = 0 := by
    show (if k < k then -(A4 kk kk / 2 ^ e0) else 0) = 0
    rw [if_neg (Nat.lt_irrefl k)]
  have E4 : SEquiv p M A4 :=
    sequiv_left E3 (rowOp_inv kk g hg0) _ (fun i j => (rowOp_mul kk g A3 i j).symm)
  have E5 : SEquiv p M A5 :=
    sequiv_right E4 (colOp_inv kk h hh0) _ (fun i j => (colOp_mul kk h A4 i j).symm)
  -- facts about the permutation
  have σr_fix : ∀ i : Fin n, i.val < k → σr i = i := fun i hi =>
    swapF_fix kk i0 i (fin_ne_of_val (by rw [hkkv]; omega)) (fin_ne_of_val (by omega))
  have σc_fix : ∀ i : Fin n, i.val < k → σc i = i := fun i hi =>
    swapF_fix kk j0 i (fin_ne_of_val (by rw [hkkv]; omega)) (fin_ne_of_val (by omega))
  have σr_ge : ∀ i : Fin n, k ≤ i.val → k ≤ (σr i).val := fun i hi =>
    swapF_ge kk i0 i k (by rw [hkkv]; exact Nat.le_refl k) hi0 hi
  have σc_ge : ∀ i : Fin n, k ≤ i.val → k ≤ (σc i).val := fun i hi =>
    swapF_ge kk j0 i k (by rw [hkkv]; exact Nat.le_refl k) hj0 hi
  -- old targets on A2
  have F1 : ∀ i j : Fin n, (i.val < k ∨ j.val < k) →
      (2 : Int) ^ p ∣ A2 i j - (if i = j then (2 : Int) ^ e i else 0) := by
    intro i j hij
    show (2 : Int) ^ p ∣ A (σr i) (σc j) - _
    by_cases hi : i.val < k
    · rw [σr_fix i hi]
      by_cases hj : j.val < k
      · rw [σc_fix j hj]; exact hT i j (Or.inl hi)
      · have hj' := σc_ge j (by omega)
        have := hT i (σc j) (Or.inl hi)
        rw [if_neg (fin_ne_of_val (by omega))] at this
        rw [if_neg (fin_ne_of_val (by omega))]; exact this
    · have hj : j.val < k := by omega
      rw [σc_fix j hj]
      have hi' := σr_ge i (by omega)
      have := hT (σr i) j (Or.inr hj)
      rw [if_neg (fin_ne_of_val (by omega))] at this
      rw [if_neg (fin_ne_of_val (by omega))]; exact this
  -- block divisibility of A2 and A3
  have F2 : ∀ q : Int, (∀ i j : Fin n, k ≤ i.val → k ≤ j.val → q ∣ A i j) →
      ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → q ∣ A3 i j := by
    intro q hq i j hi hj
    exact Int.dvd_trans (hq _ _ (σr_ge i hi) (σc_ge j hj)) (Int.dvd_mul_left _ _)
  have F3 : ∀ q : Int, (∀ i j : Fin n, k ≤ i.val → k ≤ j.val → q ∣ A3 i j) →
      ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → q ∣ A5 i j := by
    intro q hq i j hi hj
    have h4 : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → q ∣ A4 i j := by
      intro i j hi hj
      exact Int.dvd_add (hq i j hi hj)
        (Int.dvd_trans (hq kk j (by rw [hkkv]; exact Nat.le_refl k) hj) (Int.dvd_mul_left _ _))
    exact Int.dvd_add (h4 i j hi hj)
      (Int.dvd_trans (h4 i kk hi (by rw [hkkv]; exact Nat.le_refl k)) (Int.dvd_mul_right _ _))
  have B3 : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → (2 : Int) ^ e0 ∣ A3 i j := F2 _ hall
  -- rows other than kk are unchanged by the scaling
  have A3_ne : ∀ i j : Fin n, i ≠ kk → A3 i j = A2 i j := by
    intro i j hi; show (if i = kk then w' else 1) * A2 i j = A2 i j
    rw [if_neg hi, Int.one_mul]
  have A3_kk : ∀ j : Fin n, A3 kk j = w' * A2 kk j := by
    intro j; show (if kk = kk then w' else 1) * A2 kk j = _
    rw [if_pos rfl]
  -- targets of A3 in old rows/columns
  have T3 : ∀ i j : Fin n, (i.val < k ∨ j.val < k) →
      (2 : Int) ^ p ∣ A3 i j - (if i = j then (2 : Int) ^ e i else 0) := by
    intro i j hij
    by_cases hik : i = kk
    · have hj : j.val < k := by
        rcases hij with h | h
        · rw [hik, hkkv] at h; omega
        · exact h
      have hne : i ≠ j := fin_ne_of_val (by rw [hik, hkkv]; omega)
      rw [if_neg hne, Int.sub_zero, hik, A3_kk]
      have := F1 kk j (Or.inr hj)
      rw [if_neg (fin_ne_of_val (by rw [hkkv]; omega)), Int.sub_zero] at this
      exact Int.dvd_trans this (Int.dvd_mul_left _ _)
    · rw [A3_ne i j hik]; exact F1 i j hij
  -- the pivot
  have piv : (2 : Int) ^ p ∣ A3 kk kk - 2 ^ e0 := by
    rw [A3_kk]
    have e2 : A2 kk kk = A i0 j0 := by
      show A (swapF kk i0 kk) (swapF kk j0 kk) = _
      rw [swapF_left, swapF_left]
    rw [e2, hw]
    have : w' * (2 ^ e0 * w) - 2 ^ e0 = 2 ^ e0 * (w * w' - 1) := by int_ring
    rw [this]; exact Int.dvd_trans hww' (Int.dvd_mul_left _ _)
  have g_le : ∀ i : Fin n, i.val ≤ k → g i = 0 := by
    intro i hi; show (if k < i.val then _ else 0) = 0; rw [if_neg (by omega)]
  have g_gt : ∀ i : Fin n, k < i.val → g i = -(A3 i kk / 2 ^ e0) := by
    intro i hi; show (if k < i.val then _ else 0) = _; rw [if_pos hi]
  have h_le : ∀ j : Fin n, j.val ≤ k → h j = 0 := by
    intro j hj; show (if k < j.val then _ else 0) = 0; rw [if_neg (by omega)]
  have h_gt : ∀ j : Fin n, k < j.val → h j = -(A4 kk j / 2 ^ e0) := by
    intro j hj; show (if k < j.val then _ else 0) = _; rw [if_pos hj]
  have A4_def : ∀ i j, A4 i j = A3 i j + g i * A3 kk j := fun _ _ => rfl
  have A5_def : ∀ i j, A5 i j = A4 i j + A4 i kk * h j := fun _ _ => rfl
  have A4_kk : ∀ j, A4 kk j = A3 kk j := by intro j; rw [A4_def, hg0, Int.zero_mul, Int.add_zero]
  -- the new stage
  let e' : Fin n → Nat := fun i => if i.val = k then e0 else e i
  have e'_kk : ∀ i : Fin n, i.val = k → e' i = e0 := by
    intro i hi; show (if i.val = k then e0 else e i) = e0; rw [if_pos hi]
  have e'_old : ∀ i : Fin n, i.val ≠ k → e' i = e i := by
    intro i hi; show (if i.val = k then e0 else e i) = e i; rw [if_neg hi]
  refine ⟨e', A5, E5, ?_, ?_, ?_, ?_⟩
  · -- targets
    intro i j hij
    by_cases hj : j.val < k
    · rw [A5_def, h_le j (by omega), Int.mul_zero, Int.add_zero, A4_def]
      have t1 := T3 i j (Or.inr hj)
      have t2 := T3 kk j (Or.inr hj)
      rw [if_neg (fin_ne_of_val (by rw [hkkv]; omega)), Int.sub_zero] at t2
      have t3 : (2 : Int) ^ p ∣ g i * A3 kk j := Int.dvd_trans t2 (Int.dvd_mul_left _ _)
      have et : (if i = j then (2 : Int) ^ e' i else 0) = (if i = j then (2 : Int) ^ e i else 0) := by
        by_cases hij' : i = j
        · rw [if_pos hij', if_pos hij', e'_old i (by rw [hij']; omega)]
        · rw [if_neg hij', if_neg hij']
      rw [et]
      have := Int.dvd_add t1 t3
      rwa [show A3 i j - (if i = j then (2 : Int) ^ e i else 0) + g i * A3 kk j =
        A3 i j + g i * A3 kk j - (if i = j then (2 : Int) ^ e i else 0) by omega] at this
    · by_cases hjk : j.val = k
      · have hjkk : j = kk := Fin.ext hjk
        subst hjkk
        rw [A5_def, hh0, Int.mul_zero, Int.add_zero]
        by_cases hik : i = kk
        · subst hik
          rw [if_pos rfl, e'_kk _ hkkv, A4_kk]; exact piv
        · rw [if_neg hik, Int.sub_zero, A4_def]
          by_cases hi : i.val < k
          · rw [g_le i (by omega), Int.zero_mul, Int.add_zero]
            have := T3 i kk (Or.inl hi)
            rw [if_neg hik, Int.sub_zero] at this; exact this
          · have hi' : k < i.val := by
              have : i.val ≠ k := fun e => hik (Fin.ext e)
              omega
            rw [g_gt i hi']
            exact cancel_piv (B3 i kk (by omega) (by rw [hkkv]; exact Nat.le_refl k)) ht0 piv
      · have hj' : k < j.val := by omega
        have hi : i.val ≤ k := by omega
        have hne : i ≠ j := fin_ne_of_val (by omega)
        rw [if_neg hne, Int.sub_zero, A5_def, h_gt j hj']
        by_cases hik : i.val = k
        · have hikk : i = kk := Fin.ext hik
          subst hikk
          rw [A4_kk, A4_kk, Int.mul_comm (A3 kk kk)]
          exact cancel_piv (B3 kk j (by rw [hkkv]; exact Nat.le_refl k) (by omega)) ht0 piv
        · have hi2 : i.val < k := by omega
          rw [A4_def, A4_def, g_le i hi, Int.zero_mul, Int.add_zero, Int.zero_mul, Int.add_zero]
          have t1 := T3 i j (Or.inl hi2)
          rw [if_neg hne, Int.sub_zero] at t1
          have t2 := T3 i kk (Or.inl hi2)
          rw [if_neg (fin_ne_of_val (by rw [hkkv]; omega)), Int.sub_zero] at t2
          exact Int.dvd_add t1 (Int.dvd_trans t2 (Int.dvd_mul_right _ _))
  · -- exponents below p
    intro i hi
    by_cases hik : i.val = k
    · rw [e'_kk i hik]; exact he0p
    · rw [e'_old i hik]; exact hP i (by omega)
  · -- sorted
    intro i j hij hj
    by_cases hjk : j.val = k
    · rw [e'_kk j hjk]
      by_cases hik : i.val = k
      · rw [e'_kk i hik]; exact Nat.le_refl _
      · rw [e'_old i hik]; exact hle i (by omega)
    · rw [e'_old j hjk, e'_old i (by omega)]; exact hSo i j hij (by omega)
  · -- block divisibility
    intro i j l hi hj hl
    by_cases hlk : l.val = k
    · rw [e'_kk l hlk]; exact F3 _ B3 i j (by omega) (by omega)
    · rw [e'_old l hlk]
      exact F3 _ (F2 _ (fun a b ha hb => hD a b l ha hb (by omega))) i j (by omega) (by omega)

theorem stage_run {n p : Nat} (M : Fin n → Fin n → Int) (m : Nat) :
    ∀ (k : Nat) (e : Fin n → Nat) (A : Fin n → Fin n → Int), k + m = n → Stage p M k e A →
    ∃ k' e' A', Stage p M k' e' A' ∧ k' ≤ n ∧
      ∀ i j : Fin n, k' ≤ i.val → k' ≤ j.val → (2 : Int) ^ p ∣ A' i j := by
  induction m with
  | zero =>
    intro k e A hkm hS
    refine ⟨k, e, A, hS, by omega, fun i j hi _ => ?_⟩
    have := i.isLt; exfalso; omega
  | succ m ih =>
    intro k e A hkm hS
    by_cases hz : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → (2 : Int) ^ p ∣ A i j
    · exact ⟨k, e, A, hS, by omega, hz⟩
    · have hnz : ∃ i j : Fin n, k ≤ i.val ∧ k ≤ j.val ∧ ¬ (2 : Int) ^ p ∣ A i j := by
        apply Classical.byContradiction; intro hno
        exact hz (fun i j hi hj => Classical.byContradiction (fun hd => hno ⟨i, j, hi, hj, hd⟩))
      obtain ⟨e', A', hS'⟩ := stage_step M k (by omega) e A hS hnz
      exact ih (k + 1) e' A' (by omega) hS'

/-- **Existence of the Smith profile over `Z/2^p`.** Every square integer matrix has a Smith
    profile modulo `2^p`: invertible `P, Q` (modulo `2^p`) with `P M Q ≡ diag(1^u, 2^{e_i}, 0)`,
    `1 ≤ e_i < p`. So the hypothesis `SmithProfile` of `lifted_rank_count` / `lifted_rank_energy`
    is always satisfiable. -/
theorem smith_profile_exists (p n : Nat) (M : Fin n → Fin n → Int) :
    ∃ u v, SmithProfile p n M u v := by
  have h0 : Stage p M 0 (fun _ => 0) M :=
    ⟨sequiv_refl p M, fun i j h => by exfalso; omega, fun i h => by exfalso; omega,
      fun i j _ h => by exfalso; omega, fun i j l _ _ h => by exfalso; omega⟩
  obtain ⟨k', e', A', hS', hk'n, hz⟩ := stage_run M n 0 _ M (by omega) h0
  have hsorted := hS'.2.2.2.1
  obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, u ≤ k' ∧ (∀ i : Fin n, i.val < u → e' i = 0) ∧
      (∀ i : Fin n, u ≤ i.val → i.val < k' → 1 ≤ e' i) := by
    obtain ⟨u, hQu, hmin⟩ := nat_min
      (fun m => m = k' ∨ (m < k' ∧ ∃ i : Fin n, i.val = m ∧ 1 ≤ e' i)) k' (Or.inl rfl)
    refine ⟨u, ?_, ?_, ?_⟩
    · rcases hQu with h | ⟨h, _⟩ <;> omega
    · intro i hi
      apply Classical.byContradiction; intro hne
      have hik : i.val < k' := by rcases hQu with h | ⟨h, _⟩ <;> omega
      exact hmin i.val hi (Or.inr ⟨hik, i, rfl, by omega⟩)
    · intro i hui hik
      rcases hQu with h | ⟨_, i1, hi1, he1⟩
      · omega
      · have := hsorted i1 i (by omega) hik
        omega
  obtain ⟨⟨P, P', Q, Q', hP, hQ, hPMQ⟩, hT, hlt, _, _⟩ := hS'
  refine ⟨u, k' - u, by omega, P, P', Q, Q', e', hP.1, hP.2, hQ.1, hQ.2, hu2, ?_, ?_⟩
  · intro i h1 h2; exact ⟨hu3 i h1 (by omega), hlt i (by omega)⟩
  · intro i j
    refine cg_trans (hPMQ i j) ?_
    by_cases hsmall : i.val < k' ∨ j.val < k'
    · have := hT i j hsmall
      by_cases hij : i = j
      · subst hij
        have hi : i.val < k' := by rcases hsmall with h | h <;> exact h
        rw [if_pos rfl] at this; rw [if_pos ⟨rfl, by omega⟩]; exact this
      · rw [if_neg hij] at this; rw [if_neg (fun h => hij h.1)]; exact this
    · rw [if_neg (fun h => hsmall (Or.inl (by have := h.2; omega))), Int.sub_zero]
      exact hz i j (by omega) (by omega)

/-! ### 9.33 The curvature identity (8.2) -/

/-- Differences commute with differences: `D_{ds} (D_L f) = D_{ds ++ L} f`. -/
theorem diffs_diffs {N : Nat} (L : List (Vec N)) (f : Vec N → Int) :
    ∀ (ds : List (Vec N)) (z : Vec N), diffs ds (fun x => diffs L f x) z = diffs (ds ++ L) f z
  | [], z => rfl
  | d :: ds, z => by
    show diffs ds (diff d (fun x => diffs L f x)) z = diffs (ds ++ L) (diff d f) z
    rw [← diffs_diffs L (diff d f) ds z]
    apply diffs_congr ds; intro x
    rw [diffs_diff]; rfl

/-- `k`-fold differences of a function of degree `≤ k` do not depend on the base point (mod 2). -/
theorem diffs_base {N : Nat} (L : List (Vec N)) (f : Vec N → Int) (hf : DegLe L.length f)
    (z w : Vec N) : (diffs L f z - diffs L f w) % 2 = 0 := by
  have h := hf ((xorVec z w) :: L) rfl z
  have e : diffs ((xorVec z w) :: L) f z = diffs L f z - diffs L f w := by
    show diffs L (diff (xorVec z w) f) z = _
    rw [diffs_diff, ← xorVec_assoc, xorVec_self, xorVec_zero_left]
  rw [e] at h; exact h

/-- Product rule for two functions of degree `≤ 1` (mod 2):
    `D_u D_v (f g) ≡ D_u f · D_v g + D_v f · D_u g`. -/
theorem prod_rule {N : Nat} (f g : Vec N → Int) (hf : DegLe 1 f) (hg : DegLe 1 g)
    (u v z : Vec N) :
    (diffs [u, v] (fun x => f x * g x) z -
      (diffs [u] f zeroVec * diffs [v] g zeroVec + diffs [v] f zeroVec * diffs [u] g zeroVec)) % 2 = 0 := by
  -- shifts: f (x + d) ≡ f x - α_d
  have sh : ∀ (h : Vec N → Int), DegLe 1 h → ∀ d x, (h (xorVec x d) - (h x - diffs [d] h zeroVec)) % 2 = 0 := by
    intro h hh d x
    have := diffs_base [d] h hh x zeroVec
    have e : diffs [d] h x = h x - h (xorVec x d) := rfl
    rw [e] at this; omega
  have f1 := sh f hf u z
  have f2 := sh f hf v z
  have f3 := sh f hf v (xorVec z u)
  have g1 := sh g hg u z
  have g2 := sh g hg v z
  have g3 := sh g hg v (xorVec z u)
  have ev : diffs [u, v] (fun x => f x * g x) z =
      f z * g z - f (xorVec z u) * g (xorVec z u) -
        (f (xorVec z v) * g (xorVec z v) - f (xorVec (xorVec z v) u) * g (xorVec (xorVec z v) u)) := rfl
  have e3 : xorVec (xorVec z v) u = xorVec (xorVec z u) v := by
    rw [xorVec_assoc, xorVec_assoc, xorVec_comm v u]
  rw [ev, e3]
  generalize diffs [u] f zeroVec = a1 at *
  generalize diffs [v] f zeroVec = a2 at *
  generalize diffs [u] g zeroVec = b1 at *
  generalize diffs [v] g zeroVec = b2 at *
  have c1 := mul_cong2 f1 g1
  have c2 := mul_cong2 f2 g2
  have f3' : (f (xorVec (xorVec z u) v) - (f z - a1 - a2)) % 2 = 0 := by omega
  have g3' : (g (xorVec (xorVec z u) v) - (g z - b1 - b2)) % 2 = 0 := by omega
  have c3 := mul_cong2 f3' g3'
  have alg : f z * g z - (f z - a1) * (g z - b1) - ((f z - a2) * (g z - b2) -
      (f z - a1 - a2) * (g z - b1 - b2)) = a1 * b2 + a2 * b1 := by int_ring
  omega

/-- **(8.2) The curvature identity.** Let `P` have degree `≤ k` (`k = |rest| + 2`) and let
    `e_i, e_j, rest` be a basis of a `k`-dimensional direction space. Writing the local ANF
    coefficients as differences, `a_i(z) = D_{[k]∖i} P(z)`, `a_j(z) = D_{[k]∖j} P(z)`,
    `b_{ij}(z) = D_{[k]∖{i,j}} P(z)`, and `M_{ij} = b_{ij} + a_i a_j` (7.1), the second
    difference of `M_{ij}` along any `u, v` is, modulo 2,
    `K_{ij}(u, v) = T(u, v, e_{[k]∖{i,j}}) + A_i(u) A_j(v) + A_i(v) A_j(u)`,
    where `T` is the top (`k`-fold) derivative and `A_i(u) = T(u, e_{[k]∖i})`. -/
theorem curvature_identity {N : Nat} (P : Vec N → Int) (ei ej : Vec N) (rest : List (Vec N))
    (hP : DegLe (rest.length + 2) P) (u v z : Vec N) :
    (diffs [u, v] (fun x => diffs rest P x + diffs (ej :: rest) P x * diffs (ei :: rest) P x) z -
      (diffs (u :: v :: rest) P zeroVec +
        diffs (u :: ej :: rest) P zeroVec * diffs (v :: ei :: rest) P zeroVec +
        diffs (v :: ej :: rest) P zeroVec * diffs (u :: ei :: rest) P zeroVec)) % 2 = 0 := by
  have hlin : ∀ e : Vec N, DegLe 1 (fun x => diffs (e :: rest) P x) := by
    intro e ds hds a
    rw [diffs_diffs]
    exact hP _ (by simp [hds]; omega) a
  rw [diffs_add']
  have h1 : diffs [u, v] (fun x => diffs rest P x) z = diffs (u :: v :: rest) P z := diffs_diffs rest P [u, v] z
  have h2 := diffs_base (u :: v :: rest) P (by simpa using hP) z zeroVec
  have h3 := prod_rule _ _ (hlin ej) (hlin ei) u v z
  have d1 : diffs [u] (fun x => diffs (ej :: rest) P x) zeroVec = diffs (u :: ej :: rest) P zeroVec :=
    diffs_diffs _ P [u] zeroVec
  have d2 : diffs [v] (fun x => diffs (ei :: rest) P x) zeroVec = diffs (v :: ei :: rest) P zeroVec :=
    diffs_diffs _ P [v] zeroVec
  have d3 : diffs [v] (fun x => diffs (ej :: rest) P x) zeroVec = diffs (v :: ej :: rest) P zeroVec :=
    diffs_diffs _ P [v] zeroVec
  have d4 : diffs [u] (fun x => diffs (ei :: rest) P x) zeroVec = diffs (u :: ei :: rest) P zeroVec :=
    diffs_diffs _ P [u] zeroVec
  rw [d1, d2, d3, d4] at h3
  rw [h1]
  omega

/-! ### 9.34 Theorem 8.2: the Plücker decomposability criterion -/

/-- XOR of a list of vectors. -/
def xorList {n : Nat} : List (Vec n) → Vec n
  | [] => zeroVec
  | a :: s => xorVec a (xorList s)

/-- Linear independence over `F₂`: no nonempty sublist sums to zero. -/
def F2Indep {n : Nat} (W : List (Vec n)) : Prop :=
  ∀ s : List (Vec n), s.Sublist W → s ≠ [] → xorList s ≠ zeroVec

/-- The top form mod 2, as a Boolean. -/
def Tb {N : Nat} (P : Vec N → Int) (xs : List (Vec N)) : Bool :=
  decide (diffs xs P zeroVec % 2 = 1)

theorem xv_comm_assoc {N : Nat} (a b c : Vec N) :
    xorVec (xorVec a b) c = xorVec (xorVec a c) b := by
  rw [xorVec_assoc, xorVec_comm b c, ← xorVec_assoc]

theorem diff_comm {N : Nat} (a b : Vec N) (g : Vec N → Int) (x : Vec N) :
    diff a (diff b g) x = diff b (diff a g) x := by
  simp only [diff]; rw [xv_comm_assoc x a b]; omega

theorem diffs_perm {N : Nat} {L L' : List (Vec N)} (h : L.Perm L') :
    ∀ (g : Vec N → Int) (z : Vec N), diffs L g z = diffs L' g z := by
  induction h with
  | nil => intro g z; rfl
  | cons x _ ih => intro g z; exact ih (diff x g) z
  | swap x y l =>
    intro g z
    show diffs l (diff x (diff y g)) z = diffs l (diff y (diff x g)) z
    exact diffs_congr l (fun w => diff_comm x y g w) z
  | trans _ _ ih1 ih2 => intro g z; rw [ih1, ih2]

theorem Tb_perm {N : Nat} (P : Vec N → Int) {L L' : List (Vec N)} (h : L.Perm L') :
    Tb P L = Tb P L' := by
  unfold Tb; rw [diffs_perm h]

theorem diffs_xor_head {N : Nat} (a b : Vec N) (L : List (Vec N)) (g : Vec N → Int)
    (z : Vec N) :
    diffs (xorVec a b :: L) g z = diffs (a :: L) g z - (diffs (a :: b :: L) g z - diffs (b :: L) g z) := by
  show diffs L (diff (xorVec a b) g) z =
    diffs L (diff a g) z - (diffs L (diff b (diff a g)) z - diffs L (diff b g) z)
  rw [← diffs_sub L (diff b (diff a g)) (diff b g), ← diffs_sub L (diff a g)]
  apply diffs_congr L; intro x
  simp only [diff]
  rw [xv_comm_assoc x b a, xorVec_assoc x a b]; omega

theorem Tb_xor {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (a b : Vec N)
    (L : List (Vec N)) (hL : L.length + 1 = k) :
    Tb P (xorVec a b :: L) = xor (Tb P (a :: L)) (Tb P (b :: L)) := by
  have h2 := hP (a :: b :: L) (by simp only [List.length_cons]; omega) zeroVec
  unfold Tb; rw [diffs_xor_head]
  generalize diffs (a :: b :: L) P zeroVec = C at h2
  generalize diffs (a :: L) P zeroVec = A
  generalize diffs (b :: L) P zeroVec = B
  have hA : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hB : B % 2 = 0 ∨ B % 2 = 1 := by omega
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> simp [hA, hB] <;> omega

theorem Tb_zero {N : Nat} (P : Vec N → Int) (L : List (Vec N)) :
    Tb P (zeroVec :: L) = false := by
  unfold Tb
  have : diffs (zeroVec :: L) P zeroVec = 0 := by
    show diffs L (diff zeroVec P) zeroVec = 0
    have h0 : ∀ x, diff zeroVec P x = 0 * P x := by
      intro x; simp only [diff, xorVec_zero_right]; omega
    rw [diffs_congr L h0, diffs_mul_left]; omega
  rw [this]; decide

theorem Tb_dup2 {N : Nat} (P : Vec N → Int) (a : Vec N) (L : List (Vec N)) :
    Tb P (a :: a :: L) = false := by
  unfold Tb
  have : diffs (a :: a :: L) P zeroVec = 2 * diffs L (diff a P) zeroVec := by
    show diffs L (diff a (diff a P)) zeroVec = _
    have h0 : ∀ x, diff a (diff a P) x = 2 * diff a P x := by
      intro x; simp only [diff]
      rw [xorVec_assoc, xorVec_self, xorVec_zero_right]; omega
    rw [diffs_congr L h0, diffs_mul_left]
  rw [this]; simp

theorem mem_perm {α : Type} {a : α} : ∀ {L : List α}, a ∈ L → ∃ L', L.Perm (a :: L')
  | b :: L0, h => by
    cases h with
    | head => exact ⟨L0, List.Perm.refl _⟩
    | tail _ h' =>
      obtain ⟨L1, h1⟩ := mem_perm h'
      exact ⟨b :: L1, (h1.cons b).trans (List.Perm.swap a b L1)⟩

theorem not_nodup_perm {α : Type} : ∀ {L : List α}, ¬ L.Nodup → ∃ a L', L.Perm (a :: a :: L')
  | [], h => absurd List.nodup_nil h
  | b :: L0, h => by
    rw [List.nodup_cons] at h
    by_cases hb : b ∈ L0
    · obtain ⟨L1, h1⟩ := mem_perm hb
      exact ⟨b, L1, h1.cons b⟩
    · have : ¬ L0.Nodup := fun hn => h ⟨hb, hn⟩
      obtain ⟨a, L1, h1⟩ := not_nodup_perm this
      refine ⟨a, b :: L1, (h1.cons b).trans ?_⟩
      exact (List.Perm.swap a b (a :: L1)).trans ((List.Perm.swap a b L1).cons a)

theorem Tb_not_nodup {N : Nat} (P : Vec N → Int) {L : List (Vec N)} (h : ¬ L.Nodup) :
    Tb P L = false := by
  obtain ⟨a, L', hp⟩ := not_nodup_perm h
  rw [Tb_perm P hp, Tb_dup2]

theorem Tb_mem {N : Nat} (P : Vec N → Int) {a : Vec N} {L : List (Vec N)} (h : a ∈ L) :
    Tb P (a :: L) = false := by
  apply Tb_not_nodup; intro hn; rw [List.nodup_cons] at hn; exact hn.1 h

theorem nodup_of_Tb {N : Nat} {P : Vec N → Int} {L : List (Vec N)} (h : Tb P L = true) :
    L.Nodup := by
  apply Classical.byContradiction; intro hn; rw [Tb_not_nodup P hn] at h; exact absurd h (by decide)

/-- Additivity over a whole list in the head slot. -/
theorem Tb_xorList_false {N k : Nat} {P : Vec N → Int} (hP : DegLe k P)
    (L : List (Vec N)) (hL : L.length + 1 = k) :
    ∀ s : List (Vec N), (∀ g ∈ s, Tb P (g :: L) = false) → Tb P (xorList s :: L) = false
  | [], _ => Tb_zero P L
  | g :: s, h => by
    show Tb P (xorVec g (xorList s) :: L) = false
    rw [Tb_xor hP g (xorList s) L hL, h g (List.mem_cons_self g s),
      Tb_xorList_false hP L hL s (fun g' hg' => h g' (List.mem_cons_of_mem g hg'))]; rfl

/-- A combination of vectors already present gives zero. -/
theorem Tb_comb_others {N k : Nat} {P : Vec N → Int} (hP : DegLe k P)
    (L : List (Vec N)) (hL : L.length + 1 = k) (s : List (Vec N)) (hs : ∀ g ∈ s, g ∈ L) :
    Tb P (xorList s :: L) = false :=
  Tb_xorList_false hP L hL s (fun g hg => Tb_mem P (hs g hg))

/-- Expansion over spans: if all lists of good vectors vanish (after a prefix), so do all
    lists of vectors in their span. -/
theorem span_expand {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (Good : Vec N → Prop) :
    ∀ (L pre : List (Vec N)), pre.length + L.length = k →
      (∀ x ∈ L, ∃ s : List (Vec N), (∀ g ∈ s, Good g) ∧ x = xorList s) →
      (∀ G : List (Vec N), (∀ g ∈ G, Good g) → pre.length + G.length = k →
        Tb P (pre ++ G) = false) →
      Tb P (pre ++ L) = false
  | [], pre, _, _, hG => hG [] (fun _ h => absurd h (List.not_mem_nil _)) (by simpa using ‹_›)
  | x :: L, pre, hlen, hspan, hG => by
    obtain ⟨s, hsg, hx⟩ := hspan x (List.mem_cons_self x L)
    rw [Tb_perm P List.perm_middle, hx]
    apply Tb_xorList_false hP (pre ++ L) (by simp only [List.length_append, List.length_cons] at hlen ⊢; omega)
    intro g hg
    rw [← Tb_perm P (List.perm_middle (a := g) (l₁ := pre) (l₂ := L))]
    have e : pre ++ g :: L = (pre ++ [g]) ++ L := by simp
    rw [e]
    apply span_expand hP Good L (pre ++ [g])
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      (fun y hy => hspan y (List.mem_cons_of_mem x hy))
    intro G hGg hGl
    have e2 : (pre ++ [g]) ++ G = pre ++ (g :: G) := by simp
    rw [e2]
    apply hG (g :: G)
    · intro y hy
      cases hy with
      | head => exact hsg g hg
      | tail _ h => exact hGg y h
    · simp only [List.length_append, List.length_cons, List.length_nil] at hGl ⊢; omega

/-- `y` lies in the common kernel of the one-external-slot forms of the basis `es`. -/
def InK {N : Nat} (P : Vec N → Int) (es : List (Vec N)) (y : Vec N) : Prop :=
  ∀ g fs, es.Perm (g :: fs) → Tb P (y :: fs) = false

/-- Boolean curvature at the basis `ei :: ej :: rest`. -/
def curvB {N : Nat} (P : Vec N → Int) (ei ej : Vec N) (rest : List (Vec N)) (u v : Vec N) : Bool :=
  xor (Tb P (u :: v :: rest))
    (xor (Tb P (u :: ej :: rest) && Tb P (v :: ei :: rest)) (Tb P (v :: ej :: rest) && Tb P (u :: ei :: rest)))

def CurvFlat {N : Nat} (P : Vec N → Int) (k : Nat) : Prop :=
  ∀ ei ej rest u v, rest.length + 2 = k → Tb P (ei :: ej :: rest) = true → curvB P ei ej rest u v = false

def ClaimM {N : Nat} (P : Vec N → Int) (k m : Nat) : Prop :=
  ∀ es : List (Vec N), es.length = k → Tb P es = true →
    ∀ rs gs fs : List (Vec N), rs.length = m → gs.length = m → es.Perm (gs ++ fs) →
      (∀ r ∈ rs, InK P es r) → Tb P (rs ++ fs) = false

theorem claim_one {N k : Nat} (P : Vec N → Int) : ClaimM P k 1 := by
  intro es _ _ rs gs fs hr hg hp hK
  match rs, gs, hr, hg with
  | [r], [g], _, _ => exact hK r (List.mem_cons_self r []) g fs hp

theorem claim_two {N k : Nat} (P : Vec N → Int) (hC : CurvFlat P k) : ClaimM P k 2 := by
  intro es hk hact rs gs fs hr hg hp hK
  match rs, gs, hr, hg with
  | [r1, r2], [g1, g2], _, _ =>
    have hl := hp.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have h := hC g1 g2 fs r1 r2 (by omega) ((Tb_perm P hp).symm.trans hact)
    have a1 : Tb P (r1 :: g2 :: fs) = false := hK r1 (by simp) g1 (g2 :: fs) hp
    have a2 : Tb P (r2 :: g2 :: fs) = false := hK r2 (by simp) g1 (g2 :: fs) hp
    unfold curvB at h; rw [a1, a2] at h; simpa using h

theorem xv_cancel {N : Nat} (a b : Vec N) : xorVec (xorVec a b) b = a := by
  rw [xorVec_assoc, xorVec_self, xorVec_zero_right]

theorem claim_step {N k m : Nat} {P : Vec N → Int} (hP : DegLe k P) (_hm : 2 ≤ m)
    (h2 : ClaimM P k 2) (hm' : ClaimM P k m) : ClaimM P k (m + 1) := by
  intro es hk hact rs gs fs hr hg hp hK
  match rs, gs, hr, hg with
  | r :: rs0, g :: gs0, hr, hg =>
    have hr0 : rs0.length = m := by simpa using hr
    have hg0 : gs0.length = m := by simpa using hg
    have hl := hp.length_eq
    simp only [List.length_append, List.length_cons] at hl
    have hrK : InK P es r := hK r (List.mem_cons_self r rs0)
    -- the sheared basis
    have hpW : es.Perm (g :: (gs0 ++ fs)) := hp
    have hrW : Tb P (r :: (gs0 ++ fs)) = false := hrK g _ hpW
    have hlenW : (gs0 ++ fs).length + 1 = k := by simp only [List.length_append]; omega
    have hact' : Tb P (xorVec g r :: (gs0 ++ fs)) = true := by
      rw [Tb_xor hP g r _ hlenW, ← Tb_perm P hpW, hact, hrW]; rfl
    have hK' : ∀ y, InK P es y → InK P (xorVec g r :: (gs0 ++ fs)) y := by
      intro y hy g' fs' hp'
      by_cases he : g' = xorVec g r
      · subst he
        exact (Tb_perm P ((hp'.cons_inv).cons y)).symm ▸ hy g _ hpW
      · have hmem : g' ∈ xorVec g r :: (gs0 ++ fs) := hp'.symm.subset (List.mem_cons_self g' fs')
        have hmW : g' ∈ gs0 ++ fs := by
          cases hmem with
          | head => exact absurd rfl he
          | tail _ h => exact h
        obtain ⟨W', hW'⟩ := mem_perm hmW
        have hp2 : (xorVec g r :: (gs0 ++ fs)).Perm (g' :: xorVec g r :: W') :=
          (hW'.cons _).trans (List.Perm.swap g' (xorVec g r) W')
        have hfs : fs'.Perm (xorVec g r :: W') := (hp'.symm.trans hp2).cons_inv
        have hlW' : W'.length + 2 = k := by
          have := hW'.length_eq; simp only [List.length_append, List.length_cons] at this; omega
        have hes : es.Perm (g' :: g :: W') :=
          hpW.trans ((hW'.cons g).trans (List.Perm.swap g' g W'))
        rw [Tb_perm P (hfs.cons y), Tb_perm P (List.Perm.swap (xorVec g r) y W'),
          Tb_xor hP g r (y :: W') (by simp only [List.length_cons]; omega),
          Tb_perm P (List.Perm.swap y g W'), Tb_perm P (List.Perm.swap y r W')]
        have t1 : Tb P (y :: g :: W') = false := hy g' (g :: W') hes
        have t2 : Tb P ([y, r] ++ W') = false :=
          h2 es hk hact [y, r] [g', g] W' rfl rfl hes (by
            intro z hz
            cases hz with
            | head => exact hy
            | tail _ h => cases h with
              | head => exact hrK
              | tail _ h => exact absurd h (List.not_mem_nil _))
        rw [t1]; simpa using t2
    have ih := hm' (xorVec g r :: (gs0 ++ fs)) (by simp only [List.length_cons, List.length_append]; omega)
      hact' rs0 gs0 (xorVec g r :: fs) hr0 hg0 List.perm_middle.symm
      (fun z hz => hK' z (hK z (List.mem_cons_of_mem r hz)))
    have hlen2 : (rs0 ++ fs).length + 1 = k := by simp only [List.length_append]; omega
    rw [Tb_perm P List.perm_middle, Tb_xor hP g r _ hlen2] at ih
    have t3 : Tb P (g :: (rs0 ++ fs)) = false := by
      rw [← Tb_perm P List.perm_middle]
      exact hm' es hk hact rs0 gs0 (g :: fs) hr0 hg0 (hpW.trans List.perm_middle.symm)
        (fun z hz => hK z (List.mem_cons_of_mem r hz))
    rw [t3] at ih; simpa using ih

theorem claim_all {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (hC : CurvFlat P k) :
    ∀ m, 1 ≤ m → ClaimM P k m
  | 0, h => absurd h (by decide)
  | 1, _ => claim_one P
  | 2, _ => claim_two P hC
  | m + 3, _ => claim_step hP (by omega) (claim_two P hC) (claim_all hP hC (m + 2) (by omega))

/-- All `(position, complement)` splittings of a list. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: L => (a, L) :: (picks L).map (fun p => (p.1, a :: p.2))

theorem picks_perm {α : Type} : ∀ (L : List α), ∀ p ∈ picks L, L.Perm (p.1 :: p.2)
  | [], p, h => absurd h (List.not_mem_nil _)
  | a :: L, p, h => by
    cases h with
    | head => exact List.Perm.refl _
    | tail _ h =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
      exact ((picks_perm L q hq).cons a).trans (List.Perm.swap q.1 a q.2)

theorem picks_fst {α : Type} : ∀ (L : List α), (picks L).map Prod.fst = L
  | [] => rfl
  | a :: L => by
    show a :: ((picks L).map (fun p => (p.1, a :: p.2))).map Prod.fst = a :: L
    rw [List.map_map]; exact congrArg _ (picks_fst L)

theorem xorList_cons_shift {N : Nat} (x g S : Vec N) :
    xorVec x (xorVec g S) = xorVec g (xorVec x S) := by
  rw [← xorVec_assoc, xorVec_comm x g, xorVec_assoc]

theorem decomp_aux {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (es : List (Vec N))
    (hk : es.length = k) (hact : Tb P es = true) :
    ∀ Q : List (Vec N × List (Vec N)), (∀ p ∈ Q, es.Perm (p.1 :: p.2)) → (Q.map Prod.fst).Nodup →
      ∀ x, ∃ s : List (Vec N), (∀ g ∈ s, g ∈ es) ∧
        ∀ p ∈ Q, Tb P (xorVec x (xorList s) :: p.2) = false
  | [], _, _, x => ⟨[], fun _ h => absurd h (List.not_mem_nil _), fun _ h => absurd h (List.not_mem_nil _)⟩
  | (g, R) :: Q, hQ, hnd, x => by
    have hnd' : g ∉ Q.map Prod.fst ∧ (Q.map Prod.fst).Nodup := List.nodup_cons.1 hnd
    obtain ⟨s', hs'e, hs'⟩ := decomp_aux hP es hk hact Q (fun p hp => hQ p (List.mem_cons_of_mem _ hp))
      hnd'.2 x
    have hgR : es.Perm (g :: R) := hQ (g, R) (List.mem_cons_self _ _)
    have hlen : ∀ p ∈ (g, R) :: Q, p.2.length + 1 = k := by
      intro p hp; have := (hQ p hp).length_eq; simp only [List.length_cons] at this; omega
    cases hT : Tb P (xorVec x (xorList s') :: R) with
    | false =>
      refine ⟨s', hs'e, ?_⟩
      intro p hp
      cases hp with
      | head => exact hT
      | tail _ h => exact hs' p h
    | true =>
      refine ⟨g :: s', ?_, ?_⟩
      · intro g' hg'
        cases hg' with
        | head => exact hgR.symm.subset (List.mem_cons_self g R)
        | tail _ h => exact hs'e g' h
      · intro p hp
        show Tb P (xorVec x (xorVec g (xorList s')) :: p.2) = false
        rw [xorList_cons_shift, Tb_xor hP g _ p.2 (hlen p hp)]
        cases hp with
        | head => rw [hT, ← Tb_perm P hgR, hact]; rfl
        | tail _ h =>
          have hpp := hQ p (List.mem_cons_of_mem _ h)
          have hne : g ≠ p.1 := by
            intro he; apply hnd'.1; rw [he]; exact List.mem_map_of_mem _ h
          have hgin : g ∈ p.1 :: p.2 := hpp.subset (hgR.symm.subset (List.mem_cons_self g R))
          have hg2 : g ∈ p.2 := by
            cases hgin with
            | head => exact absurd rfl hne
            | tail _ h' => exact h'
          rw [Tb_mem P hg2, hs' p h]; rfl

theorem InK_of_picks {N : Nat} {P : Vec N → Int} {es : List (Vec N)} {y : Vec N}
    (h : ∀ p ∈ picks es, Tb P (y :: p.2) = false) : InK P es y := by
  intro g fs hp
  have hg : g ∈ (picks es).map Prod.fst := by rw [picks_fst]; exact hp.symm.subset (List.mem_cons_self g fs)
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hg
  have h1 := picks_perm es q hq
  rw [hqe] at h1
  rw [← Tb_perm P (((h1.symm.trans hp).cons_inv).cons y)]
  exact h q hq

/-- Every vector is a combination of basis vectors plus a kernel vector. -/
theorem decomp {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (es : List (Vec N))
    (hk : es.length = k) (hact : Tb P es = true) (x : Vec N) :
    ∃ s : List (Vec N), (∀ g ∈ s, g ∈ es) ∧ InK P es (xorVec x (xorList s)) := by
  obtain ⟨s, hs, h⟩ := decomp_aux hP es hk hact (picks es) (picks_perm es)
    (by rw [picks_fst]; exact nodup_of_Tb hact) x
  exact ⟨s, hs, InK_of_picks h⟩

theorem split_list {α : Type} (A B : α → Prop) :
    ∀ G : List α, (∀ x ∈ G, A x ∨ B x) →
      ∃ G1 G2, G.Perm (G1 ++ G2) ∧ (∀ x ∈ G1, A x) ∧ (∀ x ∈ G2, B x)
  | [], _ => ⟨[], [], List.Perm.refl _, fun _ h => absurd h (List.not_mem_nil _),
      fun _ h => absurd h (List.not_mem_nil _)⟩
  | x :: G, h => by
    obtain ⟨G1, G2, hp, h1, h2⟩ := split_list A B G (fun y hy => h y (List.mem_cons_of_mem x hy))
    rcases h x (List.mem_cons_self x G) with hx | hx
    · refine ⟨x :: G1, G2, hp.cons x, ?_, h2⟩
      intro y hy; cases hy with
      | head => exact hx
      | tail _ h => exact h1 y h
    · refine ⟨G1, x :: G2, (hp.cons x).trans List.perm_middle.symm, h1, ?_⟩
      intro y hy; cases hy with
      | head => exact hx
      | tail _ h => exact h2 y h

theorem submultiset {α : Type} :
    ∀ (fs es : List α), fs.Nodup → (∀ x ∈ fs, x ∈ es) → ∃ gs, es.Perm (fs ++ gs)
  | [], es, _, _ => ⟨es, List.Perm.refl _⟩
  | a :: fs, es, hnd, hsub => by
    have hnd' := List.nodup_cons.1 hnd
    obtain ⟨es', he'⟩ := mem_perm (hsub a (List.mem_cons_self a fs))
    have hsub' : ∀ x ∈ fs, x ∈ es' := by
      intro x hx
      have hx2 : x ∈ a :: es' := he'.subset (hsub x (List.mem_cons_of_mem a hx))
      cases hx2 with
      | head => exact absurd hx hnd'.1
      | tail _ h => exact h
    obtain ⟨gs, hgs⟩ := submultiset fs es' hnd'.2 hsub'
    exact ⟨gs, he'.trans (hgs.cons a)⟩

/-- Lemma V: kernel vectors kill the top form. -/
theorem kernel_kills {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (hC : CurvFlat P k)
    (es : List (Vec N)) (hk : es.length = k) (hact : Tb P es = true) (y : Vec N) (hy : InK P es y)
    (L : List (Vec N)) (hL : L.length + 1 = k) : Tb P (y :: L) = false := by
  have e : y :: L = [y] ++ L := rfl
  rw [e]
  apply span_expand hP (fun g => InK P es g ∨ g ∈ es) L [y] (by simp only [List.length_cons, List.length_nil]; omega)
  · intro x _
    obtain ⟨s, hs, hK⟩ := decomp hP es hk hact x
    refine ⟨xorVec x (xorList s) :: s, ?_, ?_⟩
    · intro g hg; cases hg with
      | head => exact Or.inl hK
      | tail _ h => exact Or.inr (hs g h)
    · show x = xorVec (xorVec x (xorList s)) (xorList s); rw [xv_cancel]
  · intro G hG hGl
    obtain ⟨G1, G2, hp, h1, h2⟩ := split_list _ _ G hG
    have hpl := hp.length_eq
    simp only [List.length_append] at hpl
    simp only [List.length_cons, List.length_nil] at hGl
    show Tb P (y :: G) = false
    rw [Tb_perm P (hp.cons y)]
    by_cases hnd : G2.Nodup
    · obtain ⟨gs, hgs⟩ := submultiset G2 es hnd h2
      have hl2 := hgs.length_eq
      simp only [List.length_append] at hl2
      have := claim_all hP hC (G1.length + 1) (by omega) es hk hact (y :: G1) gs G2
        (by simp) (by omega) (hgs.trans List.perm_append_comm)
        (by intro z hz; cases hz with
            | head => exact hy
            | tail _ h => exact h1 z h)
      exact this
    · apply Tb_not_nodup; intro hn
      exact hnd (hn.sublist ((List.sublist_append_right G1 G2).cons y))

theorem get_succ_cons {α : Type} (a : α) (W : List α) (i : Fin W.length) :
    (a :: W).get i.succ = W.get i := by cases i; rfl

theorem sel_aux {b : Nat} : ∀ (W : List (Vec b)) (y : Fin W.length → Bool),
    ∃ s : List (Vec b), s.Sublist W ∧
      (∀ l, xorList s l =
        decide (fsum W.length (fun i => if y i then (if W.get i l then (1 : Int) else 0) else 0) % 2 = 1)) ∧
      ((∃ i, y i = true) → s ≠ [])
  | [], _ => ⟨[], List.Sublist.slnil, fun _ => by simp [xorList, zeroVec, fsum],
      fun ⟨i, _⟩ => i.elim0⟩
  | a :: W, y => by
    obtain ⟨s', hs', hv', hne'⟩ := sel_aux W (fun i => y i.succ)
    have hF : ∀ l, fsum (a :: W).length
        (fun i => if y i then (if (a :: W).get i l then (1 : Int) else 0) else 0) =
        (if y ⟨0, Nat.zero_lt_succ _⟩ then (if a l then 1 else 0) else 0) +
        fsum W.length (fun i => if y i.succ then (if W.get i l then (1 : Int) else 0) else 0) := by
      intro l
      show _ + _ = _
      congr 1
    cases hy0 : y ⟨0, Nat.zero_lt_succ _⟩ with
    | true =>
      refine ⟨a :: s', hs'.cons₂ a, ?_, fun _ => List.cons_ne_nil _ _⟩
      intro l
      rw [hF l, hy0]
      show xor (a l) (xorList s' l) = _
      rw [hv' l]
      generalize fsum W.length _ = F
      have hFp : F % 2 = 0 ∨ F % 2 = 1 := by omega
      cases a l <;> rcases hFp with h | h <;> simp [h] <;> omega
    | false =>
      refine ⟨s', hs'.cons a, ?_, ?_⟩
      · intro l; rw [hF l, hy0, hv' l]; simp
      · rintro ⟨i, hi⟩
        apply hne'
        match i, hi with
        | ⟨0, _⟩, hi => rw [hy0] at hi; exact absurd hi (by decide)
        | ⟨j + 1, hj⟩, hi => exact ⟨⟨j, Nat.lt_of_succ_lt_succ hj⟩, hi⟩

/-- More than `b` vectors in `F₂^b` are dependent. -/
theorem dep_list {b : Nat} (W : List (Vec b)) (hb : b < W.length) :
    ∃ s : List (Vec b), s.Sublist W ∧ s ≠ [] ∧ xorList s = zeroVec := by
  obtain ⟨y, hy, hdiv⟩ := f2_dependent hb (fun i l => if W.get i l then (1 : Int) else 0)
  obtain ⟨s, hs, hval, hne⟩ := sel_aux W y
  refine ⟨s, hs, hne hy, funext fun l => ?_⟩
  have h : (2 : Int) ∣ fsum W.length (fun i => if y i then (if W.get i l then (1 : Int) else 0) else 0) :=
    hdiv l
  rw [hval l]; simp only [zeroVec]
  exact decide_eq_false (by omega)

/-- `k` independent vectors span `F₂^k`. -/
theorem indep_spans {k : Nat} (W : List (Vec k)) (hW : W.length = k) (hI : F2Indep W)
    (v : Vec k) : ∃ s : List (Vec k), s.Sublist W ∧ v = xorList s := by
  obtain ⟨s, hs, hne, hz⟩ := dep_list (v :: W) (by simp only [List.length_cons]; omega)
  cases hs with
  | cons _ h => exact absurd hz (hI s h hne)
  | cons₂ _ h =>
    refine ⟨_, h, ?_⟩
    have hz' : xorVec v (xorList _) = zeroVec := hz
    rw [← xv_cancel v (xorList _), hz', xorVec_zero_left]

theorem lin_zero {N k : Nat} (ℓ : Vec N → Vec k)
    (hlin : ∀ x y, ℓ (xorVec x y) = xorVec (ℓ x) (ℓ y)) : ℓ zeroVec = zeroVec := by
  have h := hlin zeroVec zeroVec
  rw [xorVec_self, xorVec_self] at h; exact h

theorem lin_xorList {N k : Nat} (ℓ : Vec N → Vec k)
    (hlin : ∀ x y, ℓ (xorVec x y) = xorVec (ℓ x) (ℓ y)) :
    ∀ s : List (Vec N), ℓ (xorList s) = xorList (s.map ℓ)
  | [] => lin_zero ℓ hlin
  | a :: s => by
    show ℓ (xorVec a (xorList s)) = xorVec (ℓ a) (xorList (s.map ℓ))
    rw [hlin, lin_xorList ℓ hlin s]

theorem not_indep_zero {k : Nat} (M : List (Vec k)) : ¬ F2Indep (zeroVec :: M) := by
  intro h
  exact h [zeroVec] ((List.nil_sublist M).cons₂ _) (List.cons_ne_nil _ _)
    (by show xorVec zeroVec zeroVec = zeroVec; exact xorVec_self _)

/-- Curvature is additive in its first argument. -/
theorem curvB_add {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (ei ej : Vec N)
    (rest : List (Vec N)) (hl : rest.length + 2 = k) (a b v : Vec N) :
    curvB P ei ej rest (xorVec a b) v = xor (curvB P ei ej rest a v) (curvB P ei ej rest b v) := by
  have h1 : (v :: rest).length + 1 = k := by simp only [List.length_cons]; omega
  have h2 : (ej :: rest).length + 1 = k := by simp only [List.length_cons]; omega
  have h3 : (ei :: rest).length + 1 = k := by simp only [List.length_cons]; omega
  unfold curvB
  rw [Tb_xor hP a b _ h1, Tb_xor hP a b _ h2, Tb_xor hP a b _ h3]
  generalize Tb P (a :: v :: rest) = A1; generalize Tb P (b :: v :: rest) = B1
  generalize Tb P (a :: ej :: rest) = A2; generalize Tb P (b :: ej :: rest) = B2
  generalize Tb P (a :: ei :: rest) = A3; generalize Tb P (b :: ei :: rest) = B3
  generalize Tb P (v :: ei :: rest) = C1; generalize Tb P (v :: ej :: rest) = C2
  cases A1 <;> cases B1 <;> cases A2 <;> cases B2 <;> cases A3 <;> cases B3 <;> cases C1 <;> cases C2 <;> rfl

theorem curvB_symm {N : Nat} (P : Vec N → Int) (ei ej : Vec N) (rest : List (Vec N))
    (u v : Vec N) : curvB P ei ej rest u v = curvB P ei ej rest v u := by
  unfold curvB
  rw [Tb_perm P (List.Perm.swap v u rest), Bool.xor_comm (Tb P (u :: ej :: rest) && _)]

theorem curvB_basis {N : Nat} {P : Vec N → Int} (ei ej : Vec N) (rest : List (Vec N))
    (hact : Tb P (ei :: ej :: rest) = true) (g : Vec N) (hg : g ∈ ei :: ej :: rest) (v : Vec N) :
    curvB P ei ej rest g v = false := by
  unfold curvB
  cases hg with
  | head =>
    rw [hact, Tb_dup2, Tb_perm P (List.Perm.swap ei v rest)]; simp
  | tail _ h =>
    cases h with
    | head =>
      rw [Tb_dup2, Tb_perm P (List.Perm.swap ei ej rest), hact, Tb_perm P (List.Perm.swap v ej rest)]
      simp
    | tail _ h =>
      rw [Tb_mem P (List.mem_cons_of_mem v h), Tb_mem P (List.mem_cons_of_mem ej h),
        Tb_mem P (List.mem_cons_of_mem ei h)]; simp

theorem curvB_zero {N : Nat} (P : Vec N → Int) (ei ej : Vec N) (rest : List (Vec N))
    (v : Vec N) : curvB P ei ej rest zeroVec v = false := by
  unfold curvB; rw [Tb_zero, Tb_zero, Tb_zero]; simp

theorem curvB_span {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (ei ej : Vec N)
    (rest : List (Vec N)) (hl : rest.length + 2 = k) (hact : Tb P (ei :: ej :: rest) = true)
    (v : Vec N) : ∀ s : List (Vec N), (∀ g ∈ s, g ∈ ei :: ej :: rest) →
      curvB P ei ej rest (xorList s) v = false
  | [], _ => curvB_zero P ei ej rest v
  | g :: s, hs => by
    show curvB P ei ej rest (xorVec g (xorList s)) v = false
    rw [curvB_add hP ei ej rest hl, curvB_basis ei ej rest hact g (hs g (List.mem_cons_self g s)),
      curvB_span hP ei ej rest hl hact v s (fun g' h => hs g' (List.mem_cons_of_mem g h))]; rfl

/-- Decomposable forms have vanishing curvature. -/
theorem forward_dir {N k : Nat} {P : Vec N → Int} (hP : DegLe k P) (ℓ : Vec N → Vec k)
    (hlin : ∀ x y, ℓ (xorVec x y) = xorVec (ℓ x) (ℓ y))
    (hT : ∀ xs : List (Vec N), xs.length = k → (Tb P xs = true ↔ F2Indep (xs.map ℓ))) :
    CurvFlat P k := by
  intro ei ej rest u v hl hact
  have hz : ∀ y, ℓ y = zeroVec → ∀ L : List (Vec N), L.length + 1 = k → Tb P (y :: L) = false := by
    intro y hy L hL
    cases h : Tb P (y :: L) with
    | false => rfl
    | true =>
      have := (hT (y :: L) (by simp only [List.length_cons]; omega)).1 h
      rw [List.map_cons, hy] at this; exact absurd this (not_indep_zero _)
  have hI : F2Indep ((ei :: ej :: rest).map ℓ) :=
    (hT _ (by simp only [List.length_cons]; omega)).1 hact
  have hdec : ∀ x, ∃ s r, (∀ g ∈ s, g ∈ ei :: ej :: rest) ∧ ℓ r = zeroVec ∧ x = xorVec r (xorList s) := by
    intro x
    obtain ⟨s'', hs'', hv⟩ := indep_spans _ (by simp only [List.length_map, List.length_cons]; omega) hI (ℓ x)
    obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.1 hs''
    refine ⟨s, xorVec x (xorList s), fun g hg => hs.subset hg, ?_, (xv_cancel x _).symm⟩
    rw [hlin, lin_xorList ℓ hlin, ← hv, xorVec_self]
  obtain ⟨su, ru, hsu, hru, rfl⟩ := hdec u
  obtain ⟨sv, rv, hsv, hrv, rfl⟩ := hdec v
  have hl1 : rest.length + 1 + 1 = k := by omega
  rw [curvB_add hP ei ej rest hl, curvB_span hP ei ej rest hl hact _ su hsu, Bool.xor_false,
    curvB_symm, curvB_add hP ei ej rest hl, curvB_span hP ei ej rest hl hact _ sv hsv, Bool.xor_false]
  unfold curvB
  rw [hz rv hrv (ru :: rest) (by simp only [List.length_cons]; omega),
    hz rv hrv (ej :: rest) (by simp only [List.length_cons]; omega),
    hz ru hru (ej :: rest) (by simp only [List.length_cons]; omega)]
  simp

/-- The coordinate map `ℓ` attached to an active basis. -/
def lmap {N : Nat} (P : Vec N → Int) (es : List (Vec N)) (h : (picks es).length = es.length)
    (x : Vec N) : Vec es.length :=
  fun i => Tb P (x :: ((picks es).get ⟨i.val, by omega⟩).2)

theorem picks_length {α : Type} (L : List α) : (picks L).length = L.length := by
  have := congrArg List.length (picks_fst L); rw [List.length_map] at this; exact this

/-- Flat curvature forces decomposability. -/
theorem converse_dir {N k : Nat} (hk1 : 1 ≤ k) {P : Vec N → Int} (hP : DegLe k P)
    (hC : CurvFlat P k) :
    ∃ ℓ : Vec N → Vec k, (∀ x y, ℓ (xorVec x y) = xorVec (ℓ x) (ℓ y)) ∧
      ∀ xs : List (Vec N), xs.length = k → (Tb P xs = true ↔ F2Indep (xs.map ℓ)) := by
  by_cases hex : ∃ es : List (Vec N), es.length = k ∧ Tb P es = true
  · obtain ⟨es, hk, hact⟩ := hex
    subst hk
    have hpl := picks_length es
    have hlin : ∀ x y, lmap P es hpl (xorVec x y) =
        xorVec (lmap P es hpl x) (lmap P es hpl y) := by
      intro x y; funext i
      apply Tb_xor hP x y
      have := picks_perm es _ (List.get_mem (picks es) ⟨i.val, by omega⟩)
      have := this.length_eq; simp only [List.length_cons] at this; omega
    refine ⟨lmap P es hpl, hlin, ?_⟩
    have hker : ∀ y, lmap P es hpl y = zeroVec → InK P es y := by
      intro y hy
      apply InK_of_picks
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp
      exact congrFun hy ⟨i.val, by omega⟩
    have hV := kernel_kills hP hC es rfl hact
    intro xs hxs
    constructor
    · intro hT s'' hs'' hne hz
      obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.1 hs''
      obtain ⟨t, ht⟩ := hs.exists_perm_append
      match s, hne, hs, ht, hz with
      | a :: s0, _, _, ht, hz =>
        have hy : lmap P es hpl (xorList (a :: s0)) = zeroVec := by
          rw [lin_xorList _ hlin]; exact hz
        have hlen : (s0 ++ t).length + 1 = es.length := by
          have := ht.length_eq; simp only [List.length_append, List.length_cons] at this ⊢; omega
        have e : a = xorVec (xorList (a :: s0)) (xorList s0) := by
          show a = xorVec (xorVec a (xorList s0)) (xorList s0); rw [xv_cancel]
        have := Tb_perm P ht
        rw [hT, show (a :: s0) ++ t = a :: (s0 ++ t) from rfl, e, Tb_xor hP _ _ _ hlen,
          hV _ (hker _ hy) _ hlen,
          Tb_comb_others hP _ hlen s0 (fun g hg => List.mem_append_left t hg)] at this
        exact absurd this (by decide)
    · intro hI
      apply Classical.byContradiction; intro hT
      have hT' : Tb P xs = false := by simpa using hT
      have hall : Tb P ([] ++ es) = false := by
        apply span_expand hP (fun g => InK P es g ∨ g ∈ xs) es [] (by simp)
        · intro g _
          obtain ⟨s'', hs'', hv⟩ := indep_spans _ (by rw [List.length_map]; exact hxs) hI
            (lmap P es hpl g)
          obtain ⟨s, hs, rfl⟩ := List.sublist_map_iff.1 hs''
          refine ⟨xorVec g (xorList s) :: s, ?_, ?_⟩
          · intro z hz
            cases hz with
            | head =>
              left; apply hker
              rw [hlin, lin_xorList _ hlin, ← hv, xorVec_self]
            | tail _ h => exact Or.inr (hs.subset h)
          · show g = xorVec (xorVec g (xorList s)) (xorList s); rw [xv_cancel]
        · intro G hG hGl
          simp only [List.nil_append, List.length_nil, Nat.zero_add] at hGl ⊢
          obtain ⟨G1, G2, hp, h1, h2⟩ := split_list _ _ G hG
          rw [Tb_perm P hp]
          match G1, h1 with
          | y :: G1', h1 =>
            exact hV y (h1 y (List.mem_cons_self y G1')) _
              (by have := hp.length_eq; simp at this ⊢; omega)
          | [], _ =>
            by_cases hnd : G2.Nodup
            · obtain ⟨gs, hgs⟩ := submultiset G2 xs hnd h2
              have hl2 := hgs.length_eq
              have hlp := hp.length_eq
              simp only [List.length_append, List.length_nil, Nat.zero_add] at hl2 hlp
              have hgs0 : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hgs0
              rw [List.append_nil] at hgs
              show Tb P G2 = false
              rw [← Tb_perm P hgs]; exact hT'
            · exact Tb_not_nodup P hnd
      rw [List.nil_append, hact] at hall; exact absurd hall (by decide)
  · refine ⟨fun _ => zeroVec, fun _ _ => (xorVec_self _).symm, ?_⟩
    intro xs hxs
    constructor
    · intro h; exact absurd ⟨xs, hxs, h⟩ hex
    · intro hI
      match xs, hxs with
      | x :: xs', _ => exact absurd hI (not_indep_zero _)
      | [], h => exact absurd h (by simp only [List.length_nil]; omega)

theorem curv_parity (A B C D E : Int) :
    (A + B * C + D * E) % 2 = 0 ↔
      xor (decide (A % 2 = 1)) (xor (decide (B % 2 = 1) && decide (C % 2 = 1))
        (decide (D % 2 = 1) && decide (E % 2 = 1))) = false := by
  have h1 := Int.mul_emod B C 2
  have h2 := Int.mul_emod D E 2
  have hA : A % 2 = 0 ∨ A % 2 = 1 := by omega
  have hB : B % 2 = 0 ∨ B % 2 = 1 := by omega
  have hC : C % 2 = 0 ∨ C % 2 = 1 := by omega
  have hD : D % 2 = 0 ∨ D % 2 = 1 := by omega
  have hE : E % 2 = 0 ∨ E % 2 = 1 := by omega
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    rcases hD with hD | hD <;> rcases hE with hE | hE <;>
    rw [hB, hC] at h1 <;> rw [hD, hE] at h2 <;> simp [hA, hB, hC, hD, hE] <;> omega

/-- **Theorem 8.2 (Plücker decomposability criterion).** Let `P` have degree `≤ k` (`k ≥ 1`) and
    let `T(x₁,…,x_k) = D_{x₁}⋯D_{x_k} P (0) mod 2` be its top form. The curvature (8.2) vanishes
    for every active basis `ei, ej, rest` and every pair `u, v` if and only if `T` is decomposable:
    there is an `F₂`-linear `ℓ : F₂^N → F₂^k` with `T(x₁,…,x_k) = 1` exactly when
    `ℓ x₁, …, ℓ x_k` are linearly independent, i.e. `T = ℓ₁ ∧ ⋯ ∧ ℓ_k` over `F₂`. -/
theorem plucker_decomposability {N k : Nat} (hk : 1 ≤ k) (P : Vec N → Int) (hP : DegLe k P) :
    (∀ (ei ej : Vec N) (rest : List (Vec N)) (u v : Vec N), rest.length + 2 = k →
        diffs (ei :: ej :: rest) P zeroVec % 2 = 1 →
        (diffs (u :: v :: rest) P zeroVec +
          diffs (u :: ej :: rest) P zeroVec * diffs (v :: ei :: rest) P zeroVec +
          diffs (v :: ej :: rest) P zeroVec * diffs (u :: ei :: rest) P zeroVec) % 2 = 0) ↔
    ∃ ℓ : Vec N → Vec k, (∀ x y, ℓ (xorVec x y) = xorVec (ℓ x) (ℓ y)) ∧
      ∀ xs : List (Vec N), xs.length = k →
        (diffs xs P zeroVec % 2 = 1 ↔ F2Indep (xs.map ℓ)) := by
  have hTb : ∀ xs : List (Vec N), Tb P xs = true ↔ diffs xs P zeroVec % 2 = 1 := by
    intro xs; unfold Tb; simp
  constructor
  · intro h
    have hC : CurvFlat P k := by
      intro ei ej rest u v hl hact
      have := h ei ej rest u v hl ((hTb _).1 hact)
      rw [curv_parity] at this; exact this
    obtain ⟨ℓ, hlin, hT⟩ := converse_dir hk hP hC
    exact ⟨ℓ, hlin, fun xs hxs => (hTb xs).symm.trans (hT xs hxs)⟩
  · rintro ⟨ℓ, hlin, hT⟩ ei ej rest u v hl hact
    have hC := forward_dir hP ℓ hlin (fun xs hxs => (hTb xs).trans (hT xs hxs))
    rw [curv_parity]
    exact hC ei ej rest u v hl ((hTb _).2 hact)

/-! ### 9.35 Proposition 4.4: two-level cubic reconstruction obstruction -/

/-! ### Proposition 4.4 (two-level cubic reconstruction obstruction) -/

theorem dvd_of_two_pow_mul {a b : Nat} {X : Int} (h : (2 : Int) ^ (a + b) ∣ (2 : Int) ^ a * X) :
    (2 : Int) ^ b ∣ X := by
  obtain ⟨c, hc⟩ := h
  rw [int_pow_add, Int.mul_assoc] at hc
  exact ⟨c, Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (two_pow_pos a)) hc⟩

theorem two_dvd_of_sq {z : Int} (h : (2 : Int) ∣ z * z) : (2 : Int) ∣ z := by
  have hr : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hr with hr | hr
  · exact Int.dvd_of_emod_eq_zero hr
  · exfalso
    obtain ⟨c, hc⟩ := h
    obtain ⟨q, hq⟩ : ∃ q, z = 2 * q + 1 := ⟨z / 2, by omega⟩
    subst hq
    have e : (2 * q + 1) * (2 * q + 1) = 2 * (2 * (q * q) + 2 * q) + 1 := by int_ring
    omega

theorem two_pow_dvd_of_sq : ∀ (m : Nat) (z : Int), (2 : Int) ^ (2 * m + 1) ∣ z * z →
    (2 : Int) ^ (m + 1) ∣ z
  | 0, z, h => by
    rw [show (2 : Int) ^ (2 * 0 + 1) = 2 from rfl] at h
    rw [show (2 : Int) ^ (0 + 1) = 2 from rfl]
    exact two_dvd_of_sq h
  | m + 1, z, h => by
    have h2 : (2 : Int) ∣ z * z := by
      have := two_pow_dvd_of_le (a := 1) (b := 2 * (m + 1) + 1) (by omega)
      rw [show (2 : Int) ^ 1 = 2 from rfl] at this
      exact Int.dvd_trans this h
    obtain ⟨w, hw⟩ := two_dvd_of_sq h2
    subst hw
    have e : 2 * w * (2 * w) = (2 : Int) ^ 2 * (w * w) := by
      rw [show (2 : Int) ^ 2 = 4 from rfl]; int_ring
    rw [e, show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega] at h
    obtain ⟨c, hc⟩ := two_pow_dvd_of_sq m w (dvd_of_two_pow_mul h)
    exact ⟨c, by rw [hc, Int.pow_succ (2 : Int) (m + 1)]; int_ring⟩

theorem parSign_mul (z w : Int) : parSign z * parSign w = parSign (z - w) := by
  unfold parSign
  by_cases h1 : z % 2 = 0 <;> by_cases h2 : w % 2 = 0 <;>
    by_cases h3 : (z - w) % 2 = 0 <;> simp [h1, h2, h3] <;> omega

theorem parSign_odd (z : Int) : parSign z % 2 = 1 := by
  unfold parSign; split <;> decide

/-- A character sum of a quadratic exponent has square divisible by `2^n`. -/
theorem quad_sum_sq_dvd {n : Nat} (D : Vec n → Int) (hD : DegLe 2 D) :
    (2 : Int) ^ n ∣ sumVecs (fun y => parSign (D y)) * sumVecs (fun y => parSign (D y)) := by
  have hw0 : ∀ V : Vec n → Int, walsh V zeroVec = sumVecs V := by
    intro V; unfold walsh; apply sumVecs_congr; intro x
    rw [dot_zero_left]; show V x * 1 = V x; rw [Int.mul_one]
  have hc := walsh_conv (fun y => parSign (D y)) zeroVec
  rw [hw0, hw0] at hc
  rw [← hc]
  apply sumVecs_dvd; intro a
  -- the inner sum is a character sum of the affine exponent `diff a D`
  have e1 : ∀ y, parSign (D y) * parSign (D (xorVec y a)) = parSign (diff a D y) := by
    intro y; rw [parSign_mul]; rfl
  show (2 : Int) ^ n ∣ sumVecs (fun y => parSign (D y) * parSign (D (xorVec y a)))
  rw [sumVecs_congr e1]
  let E : Vec n → Int := diff a D
  have hE : ∀ ds : List (Vec n), ds.length = 2 → ∀ b, diffs ds E b % 2 = 0 := by
    intro ds hl b; exact hD (a :: ds) (by simp [hl]) b
  obtain ⟨s, hs⟩ := linear_mod2_of_diffs2 (fun y => E y - E zeroVec) (by simp)
    (by
      intro d1 d2 b
      have := diffs_add' [d1, d2] E (fun _ => -E zeroVec) b
      rw [diffs_const [d1, d2] (by simp) _ b, Int.add_zero] at this
      show diffs [d1, d2] (fun y => E y + -E zeroVec) b % 2 = 0
      rw [this]; exact hE [d1, d2] rfl b)
  have e2 : ∀ y, parSign (E y) = parSign (E zeroVec) * sign (dot y s) := by
    intro y
    have hy := hs y
    simp only at hy
    rw [dot_comm]
    unfold parSign
    cases hd : dot s y
    · have h' : (E y - E zeroVec) % 2 = 0 := by rw [hd] at hy; exact hy
      rw [show sign false = 1 from rfl, Int.mul_one]
      by_cases h : E zeroVec % 2 = 0
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · have h' : (E y - E zeroVec) % 2 = 1 := by rw [hd] at hy; exact hy
      rw [show sign true = -1 from rfl]
      by_cases h : E zeroVec % 2 = 0
      · rw [if_pos h, if_neg (by omega)]; rfl
      · rw [if_neg h, if_pos (by omega)]; rfl
  show (2 : Int) ^ n ∣ sumVecs (fun y => parSign (E y))
  rw [sumVecs_congr e2, sumVecs_mul_left, sum_sign_dot_left]
  split
  · exact Int.dvd_mul_left _ _
  · exact ⟨0, by simp⟩

theorem dvd_mul_left_of {a b c : Int} (h : b ∣ c) : a * b ∣ a * c := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rw [hz, Int.mul_assoc]⟩

theorem walsh_smul {n : Nat} (c : Int) (U : Vec n → Int) (x : Vec n) :
    walsh (fun a => c * U a) x = c * walsh U x := by
  unfold walsh; rw [← sumVecs_mul_left]; apply sumVecs_congr; intro y; rw [Int.mul_assoc]

/-- If every value of `V` is divisible by `2^c`, then every `len`-fold difference of its Walsh
    transform is divisible by `2^(c + len)`. -/
theorem diffs_walsh_scaled_dvd {n c : Nat} (V : Vec n → Int) (h : ∀ a, (2 : Int) ^ c ∣ V a)
    (ds : List (Vec n)) (x : Vec n) :
    (2 : Int) ^ (c + ds.length) ∣ diffs ds (walsh V) x := by
  have hV : ∀ y, walsh V y = (2 : Int) ^ c * walsh (fun a => V a / (2 : Int) ^ c) y := by
    intro y; rw [← walsh_smul]; congr 1; funext a; exact (Int.mul_ediv_cancel' (h a)).symm
  rw [diffs_congr ds hV x, diffs_mul_left, int_pow_add]
  exact dvd_mul_left_of (diffs_walsh_dvd ds _ x)

/-- **Theorem 4.1 as a difference bound.** If `W ≡ 2^k (mod 2^(k+1))` with `k ≥ 2`, the
    0/1 indicator of `F` has every `(n-k+1)`-fold difference even, i.e. `deg f ≤ n - k`. -/
theorem bool_degLe_of_res {n k : Nat} (hk2 : 2 ≤ k) (hkn : k ≤ n) (F : Vec n → Bool)
    (hres : ∀ a, walshBool F a % (2 * (2 : Int) ^ k) = (2 : Int) ^ k) :
    DegLe (n - k) (fun x => if F x then (1 : Int) else 0) := by
  intro ds hl a
  have hne : ds ≠ [] := by intro h; rw [h] at hl; simp at hl
  let U : Vec n → Int := fun b => 2 * (walshBool F b / (2 * (2 : Int) ^ k)) + 1
  have hU : ∀ b, walshBool F b = (2 : Int) ^ k * U b := by
    intro b
    have e := Int.emod_add_ediv (walshBool F b) (2 * (2 : Int) ^ k)
    rw [hres b] at e
    show _ = (2 : Int) ^ k * (2 * (walshBool F b / (2 * (2 : Int) ^ k)) + 1)
    conv => lhs; rw [← e]
    int_ring
  have hUodd : ∀ b, U b % 2 = 1 := by intro b; show (2 * _ + 1) % 2 = 1; omega
  have h1 := diffs_walsh_odd_dvd U hUodd ds (by omega) a
  have hww : ∀ x, (2 : Int) ^ n * sign (F x) = (2 : Int) ^ k * walsh U x := by
    intro x
    rw [← walsh_smul]
    have := walsh_walsh (fun y => sign (F y)) x
    rw [← this]
    congr 1; funext b; exact hU b
  have hs : ∀ x, sign (F x) = 1 - 2 * (if F x then (1 : Int) else 0) := by
    intro x; cases F x <;> rfl
  have hd1 : diffs ds (fun x => (2 : Int) ^ n * sign (F x)) a =
      (2 : Int) ^ (n + 1) * (- diffs ds (fun x => if F x then (1 : Int) else 0) a) := by
    rw [diffs_mul_left, diffs_congr ds hs a, diffs_sub, diffs_const ds hne, diffs_mul_left,
      Int.pow_succ]
    int_ring
  have hd2 : diffs ds (fun x => (2 : Int) ^ n * sign (F x)) a =
      (2 : Int) ^ k * diffs ds (walsh U) a := by
    rw [← diffs_mul_left]; exact diffs_congr ds hww a
  have h3 : (2 : Int) ^ (k + (ds.length + 1)) ∣ (2 : Int) ^ k * diffs ds (walsh U) a := by
    rw [int_pow_add]; exact dvd_mul_left_of h1
  rw [← hd2, hd1, show k + (ds.length + 1) = (n + 1) + 1 by omega] at h3
  obtain ⟨c, hc⟩ := dvd_of_two_pow_mul h3
  rw [show (2 : Int) ^ 1 = 2 from rfl] at hc
  omega

theorem subB_compl {n : Nat} (x J : Vec n) :
    subB (complVec J) (complVec x) = subB x J := by
  rw [Bool.eq_iff_iff, subB_iff, subB_iff]
  simp only [complVec]
  constructor
  · intro h i hi
    have := h i
    cases hJ : J i
    · rw [hJ] at this; have := this rfl; rw [hi] at this; exact absurd this (by decide)
    · rfl
  · intro h i hi
    have := h i
    cases hx : x i
    · rfl
    · rw [hx] at this; have := this rfl
      cases hJ : J i
      · rw [hJ] at this; exact absurd this (by decide)
      · rw [hJ] at hi; exact absurd hi (by decide)

/-- A function of degree `≤ r` has even sum on every coordinate subcube `{x ⊆ J}` with
    `|J| > r`. -/
theorem subcube_sum_even {n r : Nat} (h : Vec n → Int) (hh : DegLe r h) (J : Vec n)
    (hJ : r < wt J) :
    sumVecs (fun x => if subB x J then h x else 0) % 2 = 0 := by
  have hw := wt_compl J
  have hd : n - wt J < n := by omega
  have hc : ∀ x : Vec n, complVec x = xorVec x (fun _ => true) := by
    intro x; funext i; simp [complVec, xorVec]
  have hg : DegLe (n - wt J) (fun x => if subB (complVec J) (complVec x) then (1 : Int) else 0) := by
    intro ds hl a
    have hm := degLe_monomial (complVec J)
    have e : (fun x : Vec n => if subB (complVec J) (complVec x) then (1 : Int) else 0) =
        (fun x => (fun y => if subB (complVec J) y then (1 : Int) else 0)
          (xorVec x (fun _ => true))) := by
      funext x; rw [hc x]
    rw [e, diffs_shift ds (fun y => if subB (complVec J) y then (1 : Int) else 0) (fun _ => true) a]
    exact hm ds (by omega) _
  have key := (rm_duality hd h).mp (degLe_mono hh (by omega)) _ hg
  have e : ∀ x, h x * (if subB (complVec J) (complVec x) then (1 : Int) else 0) =
      if subB x J then h x else 0 := by
    intro x; rw [subB_compl]; split <;> simp
  rw [sumVecs_congr e] at key; exact key

/-- **Sign-bit degree for a two-level cubic phase.** If `τ = (-1)^E` with `deg E ≤ 3` on
    `n = 2m+1` variables and every `|W_τ|` is `T` or `3T` (`T = 2^m`), then the sign bit of
    `W_τ` has degree at most `m + 2`. -/
theorem two_level_sign_degLe {m : Nat} (hm : 1 ≤ m) (E : Vec (2 * m + 1) → Int) (hE : DegLe 3 E)
    (htwo : ∀ x, iabs (walsh (fun y => parSign (E y)) x) = (2 : Int) ^ m ∨
      iabs (walsh (fun y => parSign (E y)) x) = 3 * (2 : Int) ^ m) :
    DegLe (m + 2) (fun x => if walsh (fun y => parSign (E y)) x < 0 then (1 : Int) else 0) := by
  generalize hτ : (fun y => parSign (E y)) = τ at htwo ⊢
  have hτy : ∀ y, τ y = parSign (E y) := fun y => by rw [← hτ]
  obtain ⟨T, hTdef⟩ : ∃ T : Int, T = (2 : Int) ^ m := ⟨_, rfl⟩
  rw [← hTdef] at htwo
  have hT : 0 < T := by rw [hTdef]; exact two_pow_pos m
  have hq : ∀ x, walsh τ x = T ∨ walsh τ x = -T ∨
      walsh τ x = 3 * T ∨ walsh τ x = -(3 * T) := by
    intro x
    have h := htwo x
    unfold iabs at h
    split at h <;> omega
  -- autocorrelations are divisible by `2^(m+1)`
  have hA : ∀ a, (2 : Int) ^ (m + 1) ∣ conv τ a := by
    intro a
    have e : conv τ a = sumVecs (fun y => parSign (diff a E y)) := by
      unfold conv; apply sumVecs_congr; intro y; rw [hτy, hτy]; exact parSign_mul _ _
    rw [e]
    apply two_pow_dvd_of_sq m
    apply quad_sum_sq_dvd
    intro ds hl b; exact hE (a :: ds) (by simp [hl]) b
  have hQ2 : ∀ (ds : List (Vec (2 * m + 1))) x,
      (2 : Int) ^ (m + 1 + ds.length) ∣ diffs ds (fun x => walsh τ x * walsh τ x) x := by
    intro ds x
    rw [diffs_congr ds (fun y => (walsh_conv τ y).symm) x]
    exact diffs_walsh_scaled_dvd _ hA ds x
  -- magnitude indicator and the `(Q/T - 1)/2` term
  let I : Vec (2 * m + 1) → Int := fun x =>
    if walsh τ x = T ∨ walsh τ x = -T then 0 else 1
  let J : Vec (2 * m + 1) → Int := fun x =>
    if walsh τ x = T then 0 else if walsh τ x = -T then -1 else if walsh τ x = 3 * T then 1 else -2
  have hI : ∀ x, walsh τ x * walsh τ x = T * T + 8 * (T * T) * I x := by
    intro x
    show _ = T * T + 8 * (T * T) * (if walsh τ x = T ∨ walsh τ x = -T then 0 else 1)
    rcases hq x with h | h | h | h <;> rw [h]
    · rw [if_pos (by omega)]; int_ring
    · rw [if_pos (by omega)]; int_ring
    · rw [if_neg (by omega)]; int_ring
    · rw [if_neg (by omega)]; int_ring
  have hJ : ∀ x, walsh τ x = T + 2 * T * J x := by
    intro x
    show _ = T + 2 * T * (if walsh τ x = T then 0 else if walsh τ x = -T then -1 else
      if walsh τ x = 3 * T then 1 else -2)
    rcases hq x with h | h | h | h <;> rw [h]
    · rw [if_pos rfl]; int_ring
    · rw [if_neg (by omega), if_pos rfl]; int_ring
    · rw [if_neg (by omega), if_neg (by omega), if_pos rfl]; int_ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; int_ring
  have h8 : 8 * (T * T) = (2 : Int) ^ (2 * m + 3) := by
    rw [hTdef, ← int_pow_add, show (8 : Int) = 2 ^ 3 from rfl, ← int_pow_add]
    congr 1; omega
  have h2T : 2 * T = (2 : Int) ^ (m + 1) := by
    rw [hTdef, Int.pow_succ, Int.mul_comm]
  have hIdeg : DegLe (m + 2) I := by
    intro ds hl a
    have hne : ds ≠ [] := by intro h; rw [h] at hl; simp at hl
    have e1 : diffs ds (fun x => walsh τ x * walsh τ x) a = 8 * (T * T) * diffs ds I a := by
      rw [diffs_congr ds hI a, diffs_add', diffs_const ds hne, diffs_mul_left, Int.zero_add]
    have := hQ2 ds a
    rw [e1, hl, h8, show m + 1 + (m + 2 + 1) = (2 * m + 3) + 1 by omega] at this
    obtain ⟨c, hc⟩ := dvd_of_two_pow_mul this
    rw [show (2 : Int) ^ 1 = 2 from rfl] at hc
    omega
  have hJdeg : DegLe m J := by
    intro ds hl a
    have hne : ds ≠ [] := by intro h; rw [h] at hl; simp at hl
    have e1 : diffs ds (walsh τ) a = 2 * T * diffs ds J a := by
      rw [diffs_congr ds hJ a, diffs_add', diffs_const ds hne, Int.zero_add]
      exact diffs_mul_left ds (2 * T) J a
    have := diffs_walsh_odd_dvd τ (fun y => by rw [hτy]; exact parSign_odd _) ds (by omega) a
    rw [e1, h2T, hl] at this
    obtain ⟨c, hc⟩ := dvd_of_two_pow_mul this
    rw [show (2 : Int) ^ 1 = 2 from rfl] at hc
    omega
  apply degLe_congr (f := fun x => I x + J x) _ (degLe_add hIdeg (degLe_mono hJdeg (by omega)))
  intro x
  show ((if walsh τ x = T ∨ walsh τ x = -T then 0 else 1) +
    (if walsh τ x = T then 0 else if walsh τ x = -T then -1 else
      if walsh τ x = 3 * T then 1 else -2) - (if walsh τ x < 0 then (1 : Int) else 0)) % 2 = 0
  rcases hq x with h | h | h | h <;> rw [h]
  · rw [if_pos (by omega), if_pos rfl, if_neg (by omega)]; rfl
  · rw [if_pos (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)]; rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega)]
    rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
    rfl

/-- **Proposition 4.4 (two-level cubic reconstruction obstruction), disagreement form.**
    Let `n = 2m + 1 ≥ 11` and `W = W_F ≡ 8 (mod 16)` (so `k = 3`, `s = 8`), with phase
    `P = W/16` cubic (an odd ANF coefficient of weight three) and residue sign
    `τ = (-1)^(P + c)`. If every `|W_τ|` is `T` or `3T` with `T = 2^m`, then the sign
    disagreements cost at least `16T`: `∑ (|W_τ| - g·W_τ) ≥ 16T`. -/
theorem two_level_cubic_disagreement {m : Nat} (hm : 5 ≤ m) (F : Vec (2 * m + 1) → Bool)
    (hres : ∀ a, walshBool F a % 16 = 8) (c : Int)
    (hcubic : ∃ I : Vec (2 * m + 1), wt I = 3 ∧
      anfCoeffInt (fun a => walshBool F a / 16) I % 2 = 1)
    (htwo : ∀ x, iabs (walsh (fun a => parSign (walshBool F a / 16 + c)) x) = (2 : Int) ^ m ∨
      iabs (walsh (fun a => parSign (walshBool F a / 16 + c)) x) = 3 * (2 : Int) ^ m) :
    16 * (2 : Int) ^ m ≤ sumVecs (fun x =>
      iabs (walsh (fun a => parSign (walshBool F a / 16 + c)) x) -
        sign (F x) * walsh (fun a => parSign (walshBool F a / 16 + c)) x) := by
  have hres3 : ∀ a, walsh (fun x => sign (F x)) a % (2 : Int) ^ (3 + 1) = (2 : Int) ^ 3 := by
    intro a; rw [show (2 : Int) ^ (3 + 1) = 16 from rfl, show (2 : Int) ^ 3 = 8 from rfl]
    exact hres a
  have hresk : ∀ a, walshBool F a % (2 * (2 : Int) ^ 3) = (2 : Int) ^ 3 := by
    intro a; rw [show 2 * (2 : Int) ^ 3 = 16 from rfl, show (2 : Int) ^ 3 = 8 from rfl]
    exact hres a
  have hP : DegLe 3 (fun a => walshBool F a / 16) := by
    intro ds hl a
    have := phase_degree_le (k := 3) (by omega) (fun x => sign (F x))
      (fun x => sign_mod2 (F x)) hres3 ds hl a
    rw [show (2 : Int) ^ (3 + 1) = 16 from rfl] at this
    exact this
  have hE : DegLe 3 (fun a => walshBool F a / 16 + c) := degLe_add hP (degLe_const c)
  have hσ := two_level_sign_degLe (m := m) (by omega) _ hE htwo
  have hf := bool_degLe_of_res (k := 3) (by omega) (by omega) F hresk
  generalize hτ : (fun a => parSign (walshBool F a / 16 + c)) = τ at hσ htwo ⊢
  let f : Vec (2 * m + 1) → Int := fun x => if F x then 1 else 0
  let σ : Vec (2 * m + 1) → Int := fun x => if walsh τ x < 0 then 1 else 0
  have hd : DegLe (2 * m + 1 - 3) (fun x => f x - σ x) :=
    degLe_congr (f := fun x => f x + σ x)
      (fun x => by show (f x + σ x - (f x - σ x)) % 2 = 0; omega)
      (degLe_add hf (degLe_mono hσ (by omega)))
  have hex : ∃ b, (f b - σ b) % 2 = 1 := by
    apply Classical.byContradiction; intro hno
    have hall : ∀ x, f x % 2 = σ x % 2 := by
      intro x
      have : ¬ (f x - σ x) % 2 = 1 := fun h => hno ⟨x, h⟩
      omega
    obtain ⟨I, hI3, hIodd⟩ := hcubic
    have hcc := complementary_coefficients (k := 3) (by omega) (by omega) F hresk I hI3
    rw [show 2 * (2 : Int) ^ 3 = 16 from rfl] at hcc
    have hw := wt_compl I
    have hs := subcube_sum_even σ hσ (complVec I) (by omega)
    have hpar := sumVecs_parity
      (f := fun x => if subB x (complVec I) then f x else 0)
      (g := fun x => if subB x (complVec I) then σ x else 0)
      (fun x => by
        show (if subB x (complVec I) = true then f x else 0) % 2 =
          (if subB x (complVec I) = true then σ x else 0) % 2
        split
        · exact hall x
        · rfl)
    have e : anfCoeff F (complVec I) =
        sumVecs (fun x => if subB x (complVec I) then f x else 0) := rfl
    omega
  have hrm := rm_min_distance (2 * m + 1 - 3) (fun x => f x - σ x) hd hex
  have hoc : 8 ≤ oddCount (fun x => f x - σ x) := by
    have e : (2 : Int) ^ (2 * m + 1 - 3) * 8 = (2 : Int) ^ (2 * m + 1) := by
      rw [show (8 : Int) = 2 ^ 3 from rfl, ← int_pow_add]; congr 1; omega
    rw [← e] at hrm
    exact Int.le_of_mul_le_mul_left hrm (two_pow_pos _)
  have hpt : ∀ x, 2 * (2 : Int) ^ m * (if (f x - σ x) % 2 = 1 then 1 else 0) ≤
      iabs (walsh τ x) - sign (F x) * walsh τ x := by
    intro x
    have h2 := htwo x
    have hT := two_pow_pos m
    show 2 * (2 : Int) ^ m * (if ((if F x then (1 : Int) else 0) -
      (if walsh τ x < 0 then (1 : Int) else 0)) % 2 = 1 then 1 else 0) ≤ _
    generalize walsh τ x = q at h2 ⊢
    generalize (2 : Int) ^ m = T at h2 hT ⊢
    unfold iabs at h2 ⊢
    cases F x <;> simp only [sign, Bool.false_eq_true, ↓reduceIte] <;>
      (repeat' split) <;> (try split at h2) <;> omega
  have hs1 := sumVecs_mono hpt
  rw [sumVecs_mul_left] at hs1
  have e2 : sumVecs (fun x => if (f x - σ x) % 2 = 1 then (1 : Int) else 0) =
      oddCount (fun x => f x - σ x) := rfl
  rw [e2] at hs1
  have hT := two_pow_pos m
  have := Int.mul_le_mul_of_nonneg_left hoc (show 0 ≤ 2 * (2 : Int) ^ m by omega)
  omega

theorem parSign_cases (z : Int) : parSign z = 1 ∨ parSign z = -1 := by
  unfold parSign; split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Proposition 4.4 (two-level cubic reconstruction obstruction), budget form.** Under the
    hypotheses of `two_level_cubic_disagreement`, a Boolean function with cap `B` whose residue
    sign is `τ` (that is, `B ≡ W τ (mod 4s)`, `s = 8`) has correlation budget
    `𝓑 = ‖W_τ‖₁ - N(B - E/(2s)) ≥ 16T`, written here after multiplying by `2s = 16`:
    `2s·16T ≤ 2s(‖W_τ‖₁ - N B) + N(B² - N)`. -/
theorem two_level_cubic_budget {m : Nat} (hm : 5 ≤ m) (F : Vec (2 * m + 1) → Bool)
    (hres : ∀ a, walshBool F a % 16 = 8) (c : Int)
    (hcubic : ∃ I : Vec (2 * m + 1), wt I = 3 ∧
      anfCoeffInt (fun a => walshBool F a / 16) I % 2 = 1)
    (htwo : ∀ x, iabs (walsh (fun a => parSign (walshBool F a / 16 + c)) x) = (2 : Int) ^ m ∨
      iabs (walsh (fun a => parSign (walshBool F a / 16 + c)) x) = 3 * (2 : Int) ^ m)
    (B : Int) (hcap : ∀ a, -B ≤ walshBool F a ∧ walshBool F a ≤ B)
    (hcong : ∀ a, (B - walshBool F a * parSign (walshBool F a / 16 + c)) % 32 = 0) :
    2 * 8 * (16 * (2 : Int) ^ m) ≤
      2 * 8 * (sumVecs (fun x => iabs (walsh (fun a => parSign (walshBool F a / 16 + c)) x)) -
        (2 : Int) ^ (2 * m + 1) * B) +
      (2 : Int) ^ (2 * m + 1) * (B * B - (2 : Int) ^ (2 * m + 1)) := by
  have h1 := two_level_cubic_disagreement hm F hres c hcubic htwo
  have hid := two_budget_identity F (fun a => parSign (walshBool F a / 16 + c))
    (fun a => parSign_cases _) 8 B (fun a => by rw [show (4 : Int) * 8 = 32 from rfl]; exact hcong a)
  dsimp only at hid
  rw [hid]
  have hB8 : B % 16 = 8 := by
    have h0 := hcong zeroVec
    have hr := hres zeroVec
    rcases parSign_cases (walshBool F zeroVec / 16 + c) with h | h <;> rw [h] at h0
    · rw [Int.mul_one] at h0; omega
    · rw [Int.mul_neg, Int.mul_one] at h0; omega
  have hj : ∀ a, 0 ≤ 8 * 8 * ((B - walshBool F a * parSign (walshBool F a / 16 + c)) / (4 * 8)) *
      (B - 8 - 2 * 8 * ((B - walshBool F a * parSign (walshBool F a / 16 + c)) / (4 * 8))) := by
    intro a
    rw [show (4 : Int) * 8 = 32 from rfl]
    have hX : -B ≤ walshBool F a * parSign (walshBool F a / 16 + c) ∧
        walshBool F a * parSign (walshBool F a / 16 + c) ≤ B := by
      have := hcap a
      rcases parSign_cases (walshBool F a / 16 + c) with h | h <;> rw [h]
      · rw [Int.mul_one]; exact this
      · rw [Int.mul_neg, Int.mul_one]; omega
    have hc := hcong a
    generalize walshBool F a * parSign (walshBool F a / 16 + c) = X at hX hc
    generalize hjd : (B - X) / 32 = j
    have hj0 : 0 ≤ j := by omega
    have hj1 : 0 ≤ B - 8 - 2 * 8 * j := by omega
    exact Int.mul_nonneg (Int.mul_nonneg (by decide) hj0) hj1
  have h2 := sumVecs_mono (f := fun _ => (0 : Int)) hj
  rw [sumVecs_const, Int.mul_zero] at h2
  omega

/-! ### 9.36 Corollary 5.2: no plateaued hyperplane restriction -/

local macro "int_ring2" : tactic =>
  `(tactic| (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.one_mul,
      Int.mul_one, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] <;> omega))

/-! ### Corollary 5.2 (no plateaued hyperplane restriction) -/

theorem mul_lit (c d x y : Int) : (c * x) * (d * y) = (c * d) * (x * y) := by
  rw [Int.mul_assoc, Int.mul_left_comm x d y, ← Int.mul_assoc]

/-- Tangent-line form of AM–GM used in place of Cauchy–Schwarz: `140 T |q| ≤ 49 q² + 100 T²`. -/
theorem tangent_bound (T q : Int) : 140 * (T * iabs q) ≤ 49 * (q * q) + 100 * (T * T) := by
  have h := sq_nonneg' (7 * iabs q - 10 * T)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, mul_lit 7 7 (iabs q) (iabs q),
    mul_lit 7 10 (iabs q) T, mul_lit 10 7 T (iabs q), mul_lit 10 10 T T, iabs_sq,
    Int.mul_comm T (iabs q)] at h
  rw [Int.mul_comm T (iabs q)]
  omega

/-- `B² ≥ 2T²` gives `5B ≥ 7T`. -/
theorem cap_ratio (T B E : Int) (hT : 0 ≤ T) (hB : 0 ≤ B) (hE : B * B = 2 * (T * T) + E)
    (hE0 : 0 ≤ E) : 7 * T ≤ 5 * B := by
  apply Classical.byContradiction; intro h
  have h1 : 5 * B < 7 * T := by omega
  have a1 : (5 * B) * (5 * B) ≤ (5 * B) * (7 * T) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have a2 : (5 * B) * (7 * T) < (7 * T) * (7 * T) := Int.mul_lt_mul_of_pos_right h1 (by omega)
  have e1 : (5 * B) * (5 * B) = 25 * (B * B) := by int_ring
  have e2 : (7 * T) * (7 * T) = 49 * (T * T) := by int_ring
  rw [e1] at a1; rw [e2] at a2
  have := sq_nonneg' T
  omega

/-- At a minimal cap (`E ≤ 4B - 5`), `B ≤ 2T`. -/
theorem cap_upper (T B E : Int) (hT : 4 ≤ T) (hB : 0 ≤ B) (hE : B * B = 2 * (T * T) + E)
    (hgap : E ≤ 4 * B - 5) : B ≤ 2 * T := by
  apply Classical.byContradiction; intro h
  have a := Int.mul_le_mul (show 2 * T + 1 ≤ B by omega) (show T ≤ B - 4 by omega)
    (by omega) (by omega)
  have e1 : (2 * T + 1) * T = 2 * (T * T) + T := by int_ring
  have e2 : B * (B - 4) = B * B - 4 * B := by int_ring
  rw [e1, e2] at a; omega

theorem scale16 (s L B E C : Int) (hs : 16 ≤ s) (hLE : 0 ≤ L * E)
    (h : L * (2 * s * B - E) ≤ 2 * s * C) : L * (32 * B - E) ≤ 32 * C := by
  have hk : 0 ≤ (s - 16) * (L * E) := Int.mul_nonneg (by omega) hLE
  have e1 : s * (L * (32 * B - E)) = 16 * (L * (2 * s * B - E)) - (s - 16) * (L * E) := by
    int_ring
  have e2 : s * (32 * C) = 16 * (2 * s * C) := by int_ring
  have : s * (L * (32 * B - E)) ≤ s * (32 * C) := by rw [e1, e2]; omega
  exact Int.le_of_mul_le_mul_left this (by omega)

/-- Arithmetic core of the bent case. -/
theorem bent_core (s B T E r C X : Int) (hs : 16 ≤ s) (hT : 32 ≤ T) (hB : 0 ≤ B)
    (hE : B * B = 2 * (T * T) + E) (hE0 : 0 ≤ E) (hgap : E ≤ 4 * B - 5)
    (hr : 2 * (T * T) - E ≤ 4 * r)
    (hC : T * T * (2 * s * B - E) ≤ 2 * s * C) (hCX : C ≤ (T * T - r) * T + X)
    (hX : 140 * T * X ≤ 49 * ((T * T) * (T * T)) + 100 * ((T * T) * r)) : False := by
  have hTT : 0 < T * T := Int.mul_pos (by omega) (by omega)
  have hLE : 0 ≤ T * T * E := Int.mul_nonneg (by omega) hE0
  have h1 := scale16 s (T * T) B E C hs hLE hC
  have h2 : T * T * (32 * B - E) ≤ 32 * ((T * T - r) * T + X) := by omega
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ 140 * T by omega)
  have e1 : 140 * T * (T * T * (32 * B - E)) = T * T * (140 * T * (32 * B - E)) := by int_ring
  have e2 : 140 * T * (32 * ((T * T - r) * T + X)) =
      4480 * ((T * T) * (T * T)) - 4480 * ((T * T) * r) + 32 * (140 * T * X) := by int_ring
  rw [e1, e2] at h3
  have h4 : T * T * (140 * T * (32 * B - E)) ≤ T * T * (6048 * (T * T) - 1280 * r) := by
    have e3 : T * T * (6048 * (T * T) - 1280 * r) =
        6048 * ((T * T) * (T * T)) - 1280 * ((T * T) * r) := by int_ring
    rw [e3]; omega
  have h5 := Int.le_of_mul_le_mul_left h4 hTT
  have e4 : 140 * T * (32 * B - E) = 4480 * (T * B) - 140 * (T * E) := by int_ring
  rw [e4] at h5
  have h6 := Int.mul_le_mul_of_nonneg_left hgap (show 0 ≤ T by omega)
  have e5 : T * (4 * B - 5) = 4 * (T * B) - 5 * T := by int_ring
  rw [e5] at h6
  have h7 := cap_ratio T B E (by omega) hB hE hE0
  have h8 := Int.mul_le_mul_of_nonneg_left h7 (show 0 ≤ T by omega)
  have e6 : T * (7 * T) = 7 * (T * T) := by int_ring
  have e7 : T * (5 * B) = 5 * (T * B) := by int_ring
  rw [e6, e7] at h8
  have h9 := cap_upper T B E (by omega) hB hE hgap
  have h10 : 32 * T ≤ T * T := Int.mul_le_mul_of_nonneg_right hT (by omega)
  omega

/-- Arithmetic core of the non-bent plateaued case. -/
theorem nonbent_core (s B T E Z : Int) (hs : 16 ≤ s) (hT : 32 ≤ T) (hB : 0 ≤ B)
    (hE : B * B = 2 * (T * T) + E) (hE0 : 0 ≤ E) (hgap : E ≤ 4 * B - 5)
    (hZ : 2 * Z ≤ T * T * T) (h : T * T * (s * B - E) ≤ 2 * s * Z) : False := by
  have hTT : 0 < T * T := Int.mul_pos (by omega) (by omega)
  have a := Int.mul_le_mul_of_nonneg_left hZ (show 0 ≤ s by omega)
  have e1 : s * (2 * Z) = 2 * s * Z := by int_ring
  have e2 : s * (T * T * T) = T * T * (s * T) := by int_ring
  rw [e1, e2] at a
  have b : T * T * (s * B - E) ≤ T * T * (s * T) := by omega
  have c := Int.le_of_mul_le_mul_left b hTT
  have h7 := cap_ratio T B E (by omega) hB hE hE0
  have d : 0 ≤ (s - 16) * (B - T) := Int.mul_nonneg (by omega) (by omega)
  have e3 : (s - 16) * (B - T) = s * B - s * T - 16 * B + 16 * T := by int_ring
  rw [e3] at d
  omega

/-- Positive divisors of powers of two are powers of two. -/
theorem dvd_two_pow_eq : ∀ (k : Nat) (d : Int), 0 < d → d ∣ (2 : Int) ^ k →
    ∃ j : Nat, d = (2 : Int) ^ j
  | 0, d, hd, ⟨c, hc⟩ => by
    have : d * c = 1 := by rw [← hc]; rfl
    exact ⟨0, by rw [Int.eq_one_of_mul_eq_one_right (by omega) this]; rfl⟩
  | k + 1, d, hd, ⟨c, hc⟩ => by
    rw [Int.pow_succ] at hc
    by_cases hev : d % 2 = 0
    · obtain ⟨d', hd'⟩ : ∃ d', d = 2 * d' := ⟨d / 2, by omega⟩
      subst hd'
      have : (2 : Int) ^ k = d' * c := by
        have e : 2 * d' * c = 2 * (d' * c) := by rw [Int.mul_assoc]
        rw [e] at hc; omega
      obtain ⟨j, hj⟩ := dvd_two_pow_eq k d' (by omega) ⟨c, this⟩
      exact ⟨j + 1, by rw [hj, Int.pow_succ, Int.mul_comm]⟩
    · have hc2 : c % 2 = 0 := by
        have h1 := Int.mul_emod d c 2
        rw [← hc, show d % 2 = 1 by omega] at h1
        omega
      obtain ⟨c', hc'⟩ : ∃ c', c = 2 * c' := ⟨c / 2, by omega⟩
      subst hc'
      have : (2 : Int) ^ k = d * c' := by
        have e : d * (2 * c') = 2 * (d * c') := by int_ring
        rw [e] at hc; omega
      exact dvd_two_pow_eq k d hd ⟨c', this⟩

/-- **Plateaued non-bent spectra are light.** On `F₂^(2h)`, if `∑ Q² = L²` (`L = 2^(2h)`) and
    `|Q| ∈ {0, V}` with `V ≠ T = 2^h`, then `2 ‖Q‖₁ ≤ T³ = L T`. -/
theorem plateau_l1 {h : Nat} (Q : Vec (2 * h) → Int)
    (hpar : sumVecs (fun x => Q x * Q x) = (2 : Int) ^ (2 * h) * (2 : Int) ^ (2 * h))
    (V : Int) (hV : ∀ x, iabs (Q x) = 0 ∨ iabs (Q x) = V) (hne : V ≠ (2 : Int) ^ h) :
    2 * sumVecs (fun x => iabs (Q x)) ≤ (2 : Int) ^ h * (2 : Int) ^ h * (2 : Int) ^ h := by
  have hL : (2 : Int) ^ (2 * h) = (2 : Int) ^ h * (2 : Int) ^ h := by
    rw [← int_pow_add]; congr 1; omega
  rw [hL] at hpar
  generalize hT : (2 : Int) ^ h = T at hpar hne ⊢
  have hT0 : 0 < T := by rw [← hT]; exact two_pow_pos h
  let ind : Vec (2 * h) → Int := fun x => if iabs (Q x) = V then 1 else 0
  have hsq : ∀ x, Q x * Q x = V * V * ind x := by
    intro x
    rw [← iabs_sq]
    show _ = V * V * (if iabs (Q x) = V then 1 else 0)
    by_cases hx : iabs (Q x) = V
    · rw [if_pos hx, hx, Int.mul_one]
    · rw [if_neg hx, (hV x).resolve_right hx]; simp
  have habs : ∀ x, iabs (Q x) = V * ind x := by
    intro x
    show _ = V * (if iabs (Q x) = V then 1 else 0)
    by_cases hx : iabs (Q x) = V
    · rw [if_pos hx, hx, Int.mul_one]
    · rw [if_neg hx, (hV x).resolve_right hx, Int.mul_zero]
  rw [sumVecs_congr hsq, sumVecs_mul_left] at hpar
  rw [sumVecs_congr habs, sumVecs_mul_left]
  generalize hS : sumVecs ind = S at hpar ⊢
  have hS1 : S ≤ T * T := by
    rw [← hS]
    have := sumVecs_mono (f := ind) (g := fun _ => (1 : Int)) (fun x => by
      show (if iabs (Q x) = V then (1 : Int) else 0) ≤ 1; split <;> omega)
    rw [sumVecs_const, hL, hT, Int.mul_one] at this; exact this
  have hTT : 0 < T * T := Int.mul_pos hT0 hT0
  have hVS : 0 ≤ V * S := by
    have := sumVecs_mono (f := fun _ => (0 : Int)) (g := fun x => iabs (Q x))
      (fun x => iabs_nonneg _)
    rw [sumVecs_const, Int.mul_zero, sumVecs_congr habs, sumVecs_mul_left, hS] at this
    exact this
  have hVV := sq_nonneg' V
  have hLL : 0 < T * T * (T * T) := Int.mul_pos hTT hTT
  -- `S > 0` and `V > 0`
  have hSpos : 0 < S := by
    apply Classical.byContradiction; intro hs
    have : V * V * S ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hVV (by omega)
    omega
  have hVpos : 0 < V := by
    apply Classical.byContradiction; intro hv
    have : V * S ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    have h0 : V * S = 0 := by omega
    have : V * V * S = 0 := by rw [Int.mul_assoc, h0, Int.mul_zero]
    omega
  -- `T ≤ V`
  have hTV : T ≤ V := by
    apply Classical.byContradiction; intro hv
    have a1 : V * V * S ≤ V * V * (T * T) := Int.mul_le_mul_of_nonneg_left hS1 hVV
    have a2 : V * V ≤ V * T := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have a3 : V * T < T * T := Int.mul_lt_mul_of_pos_right (by omega) hT0
    have a4 : V * V * (T * T) < T * T * (T * T) :=
      Int.mul_lt_mul_of_pos_right (by omega) hTT
    omega
  -- `V` is a power of two above `T`, hence `V ≥ 2T`
  have hVdvd : V ∣ (2 : Int) ^ (h + h + (h + h)) := by
    rw [int_pow_add, int_pow_add, hT]
    exact ⟨V * S, by rw [← hpar, Int.mul_assoc]⟩
  obtain ⟨j, hj⟩ := dvd_two_pow_eq _ V hVpos hVdvd
  have hj1 : h + 1 ≤ j := by
    apply Classical.byContradiction; intro hj'
    have := Int.le_of_dvd (two_pow_pos h) (two_pow_dvd_of_le (a := j) (b := h) (by omega))
    rw [← hj, hT] at this
    exact hne (by omega)
  have h2T : 2 * T ≤ V := by
    have := Int.le_of_dvd (two_pow_pos j) (two_pow_dvd_of_le (a := h + 1) (b := j) hj1)
    rw [← hj, Int.pow_succ, hT] at this; omega
  have b1 : V * S * (2 * T) ≤ V * S * V := Int.mul_le_mul_of_nonneg_left h2T hVS
  have e1 : V * S * V = V * V * S := by int_ring
  rw [e1, hpar] at b1
  have e2 : V * S * (2 * T) = T * (2 * (V * S)) := by int_ring
  have e3 : T * T * (T * T) = T * (T * T * T) := by int_ring
  rw [e2, e3] at b1
  exact Int.le_of_mul_le_mul_left b1 hT0

/-- **Corollary 5.2, one half.** In the setting of Theorem 5.1 (`partition_relaxation`) on
    `n = 2h + 1 ≥ 11` variables (`L = 2^(2h)`), at a minimal cap (`(B - 2)² < N`) with
    `s ≥ 16` (`k ≥ 4`), the restricted phase spectrum `W_{τ0}` is not plateaued:
    there is no `V` with `|W_{τ0}| ∈ {0, V}` everywhere (this includes the bent case `V = 2^h`). -/
theorem no_plateaued_half0 {h : Nat} (hh : 5 ≤ h) (g0 g1 : Vec (2 * h) → Int)
    (hg0 : ∀ x, g0 x = 1 ∨ g0 x = -1) (hg1 : ∀ x, g1 x = 1 ∨ g1 x = -1)
    (τ0 τ1 : Vec (2 * h) → Int) (hτ0 : ∀ a, τ0 a = 1 ∨ τ0 a = -1)
    (hτ1 : ∀ a, τ1 a = 1 ∨ τ1 a = -1) (s B t : Int) (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1)
    (hcap0 : ∀ a, -B ≤ walsh (fun x => g0 x + g1 x) a ∧ walsh (fun x => g0 x + g1 x) a ≤ B)
    (hcap1 : ∀ a, -B ≤ walsh (fun x => g0 x - g1 x) a ∧ walsh (fun x => g0 x - g1 x) a ≤ B)
    (hcong0 : ∀ a, (B - walsh (fun x => g0 x + g1 x) a * τ0 a) % (4 * s) = 0)
    (hcong1 : ∀ a, (B - walsh (fun x => g0 x - g1 x) a * τ1 a) % (4 * s) = 0)
    (hs16 : 16 ≤ s) (hgap : (B - 2) * (B - 2) < 2 * (2 : Int) ^ (2 * h)) :
    ¬ ∃ V : Int, ∀ x, iabs (walsh τ0 x) = 0 ∨ iabs (walsh τ0 x) = V := by
  rintro ⟨V, hV⟩
  obtain ⟨hr1, hr2, hrel⟩ := partition_relaxation g0 g1 hg0 hg1 τ0 τ1 hτ0 hτ1 s B t hs hB ht
    hcap0 hcap1 hcong0 hcong1
  have hpar : ∀ τ : Vec (2 * h) → Int, (∀ a, τ a = 1 ∨ τ a = -1) →
      sumVecs (fun x => walsh τ x * walsh τ x) = (2 : Int) ^ (2 * h) * (2 : Int) ^ (2 * h) := by
    intro τ hτ; rw [walsh_parseval]; congr 1
    have : ∀ x, τ x * τ x = 1 := fun x => by rcases hτ x with e | e <;> rw [e] <;> rfl
    rw [sumVecs_congr this, sumVecs_const, Int.mul_one]
  have hP0 := hpar τ0 hτ0
  have hP1 := hpar τ1 hτ1
  have hpl : V ≠ (2 : Int) ^ h → 2 * sumVecs (fun x => iabs (walsh τ0 x)) ≤
      (2 : Int) ^ h * (2 : Int) ^ h * (2 : Int) ^ h := fun hne => plateau_l1 _ hP0 V hV hne
  have hB0 : 0 ≤ B := by have := hcap0 zeroVec; omega
  have hT32 : 32 ≤ (2 : Int) ^ h := by
    have := Int.le_of_dvd (two_pow_pos h) (two_pow_dvd_of_le (a := 5) (b := h) hh)
    rw [show (2 : Int) ^ 5 = 32 from rfl] at this; exact this
  have hL : (2 : Int) ^ (2 * h) = (2 : Int) ^ h * (2 : Int) ^ h := by
    rw [← int_pow_add]; congr 1; omega
  rw [hL] at hr2 hrel hgap hP1
  have hcnt : sumVecs (fun x => if g0 x = g1 x then (1 : Int) else 0) =
      (2 : Int) ^ h * (2 : Int) ^ h - sumVecs (fun x => if g0 x = g1 x then (0 : Int) else 1) := by
    rw [← hL, ← Int.mul_one ((2 : Int) ^ (2 * h)), ← sumVecs_const, ← sumVecs_sub]
    apply sumVecs_congr; intro x; split <;> rfl
  generalize hT : (2 : Int) ^ h = T at hr2 hrel hgap hP1 hpl hT32 hcnt
  generalize hρ : sumVecs (fun x => if g0 x = g1 x then (0 : Int) else 1) = ρ at hr1 hr2 hrel hcnt
  have hT0 : 0 < T := by omega
  obtain ⟨E, hE⟩ : ∃ E, B * B = 2 * (T * T) + E := ⟨B * B - 2 * (T * T), by omega⟩
  have hE0 : 0 ≤ E := by omega
  have hgapE : E ≤ 4 * B - 5 := by
    have e : (B - 2) * (B - 2) = B * B - 4 * B + 4 := by int_ring
    rw [e] at hgap; omega
  rw [hE] at hrel
  by_cases hVT : V = T
  · -- bent-type case: `|W_{τ0}| ≤ T` everywhere
    have hle : ∀ x, iabs (walsh τ0 x) ≤ T := fun x => by
      rcases hV x with e | e <;> rw [e] <;> omega
    have h11 := hrel 1 1 (by decide) (by decide)
    have eC : 1 * sumVecs (fun x => iabs (walsh τ0 x)) +
        sumVecs (fun x => if g0 x = g1 x then 0 else
          1 * iabs (walsh τ1 x) - 1 * iabs (walsh τ0 x)) =
        sumVecs (fun x => if g0 x = g1 x then iabs (walsh τ0 x) else 0) +
          sumVecs (fun x => if g0 x = g1 x then (0 : Int) else iabs (walsh τ1 x)) := by
      rw [Int.one_mul, ← sumVecs_add, ← sumVecs_add]
      apply sumVecs_congr; intro x; split <;> omega
    rw [eC] at h11
    have hY : sumVecs (fun x => if g0 x = g1 x then iabs (walsh τ0 x) else 0) ≤
        (T * T - ρ) * T := by
      have := sumVecs_mono (f := fun x => if g0 x = g1 x then iabs (walsh τ0 x) else 0)
        (g := fun x => T * (if g0 x = g1 x then (1 : Int) else 0))
        (fun x => by dsimp only; have := hle x; have := iabs_nonneg (walsh τ0 x); split <;> omega)
      rw [sumVecs_mul_left, hcnt, Int.mul_comm] at this; exact this
    have hX : 140 * T * sumVecs (fun x => if g0 x = g1 x then (0 : Int) else iabs (walsh τ1 x)) ≤
        49 * ((T * T) * (T * T)) + 100 * ((T * T) * ρ) := by
      have := sumVecs_mono
        (f := fun x => 140 * (T * (if g0 x = g1 x then (0 : Int) else iabs (walsh τ1 x))))
        (g := fun x => 49 * (walsh τ1 x * walsh τ1 x) +
          100 * (T * T) * (if g0 x = g1 x then (0 : Int) else 1))
        (fun x => by
          have htb := tangent_bound T (walsh τ1 x)
          have := sq_nonneg' (walsh τ1 x)
          dsimp only
          split
          · rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]; omega
          · rw [Int.mul_one]; exact htb)
      rw [sumVecs_mul_left, sumVecs_mul_left, sumVecs_add, sumVecs_mul_left, sumVecs_mul_left,
        hP1, hρ, ← Int.mul_assoc] at this
      have e : 100 * (T * T) * ρ = 100 * ((T * T) * ρ) := by rw [Int.mul_assoc]
      omega
    refine bent_core s B T E ρ _ _ hs16 hT32 hB0 hE hE0 hgapE (by omega) ?_ (Int.add_le_add_right hY _) hX
    have e1 : T * T * (1 * (2 * s * B - (2 * (T * T) + E) + 4 * (T * T - ρ)) +
        1 * (2 * s * B - (2 * (T * T) + E) + 4 * ρ)) = 2 * (T * T * (2 * s * B - E)) := by
      int_ring
    rw [e1] at h11
    have e2 : ∀ Z : Int, 4 * s * Z = 2 * (2 * s * Z) := fun Z => by int_ring
    rw [e2] at h11
    omega
  · have hZ := hpl hVT
    have h10 := hrel 1 0 (by decide) (by decide)
    have hU : sumVecs (fun x => if g0 x = g1 x then 0 else
        0 * iabs (walsh τ1 x) - 1 * iabs (walsh τ0 x)) ≤ 0 := by
      have := sumVecs_mono (g := fun _ => (0 : Int))
        (f := fun x => if g0 x = g1 x then 0 else 0 * iabs (walsh τ1 x) - 1 * iabs (walsh τ0 x))
        (fun x => by dsimp only; have := iabs_nonneg (walsh τ0 x); split <;> omega)
      rw [sumVecs_const, Int.mul_zero] at this; exact this
    have e1 : T * T * (1 * (2 * s * B - (2 * (T * T) + E) + 4 * (T * T - ρ)) +
        0 * (2 * s * B - (2 * (T * T) + E) + 4 * ρ)) =
        T * T * (2 * s * B + 2 * (T * T) - E - 4 * ρ) := by int_ring
    rw [e1] at h10
    have m1 : T * T * (2 * s * B - 2 * E) ≤ T * T * (2 * s * B + 2 * (T * T) - E - 4 * ρ) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by have := sq_nonneg' T; omega)
    generalize sumVecs (fun x => iabs (walsh τ0 x)) = Z at h10 hZ
    have m2 : 4 * s * (1 * Z + sumVecs (fun x => if g0 x = g1 x then 0 else
        0 * iabs (walsh τ1 x) - 1 * iabs (walsh τ0 x))) ≤ 4 * s * Z :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have e2 : T * T * (2 * s * B - 2 * E) = 2 * (T * T * (s * B - E)) := by int_ring
    have e3 : 4 * s * Z = 2 * (2 * s * Z) := by int_ring
    rw [e2] at m1
    rw [e3] at m2
    exact nonbent_core s B T E Z hs16 hT32 hB0 hE hE0 hgapE hZ (by omega)

/-- **Corollary 5.2 (no plateaued hyperplane restriction in the higher-valuation regime).**
    At a minimal cap with `k ≥ 4` (`s ≥ 16`) and `n = 2h + 1 ≥ 11`, neither restriction of the
    phase to the coordinate hyperplane `a₀ = 0` nor to its complement `a₀ = 1` has a
    plateaued spectrum (bent included). -/
theorem no_plateaued_hyperplane {h : Nat} (hh : 5 ≤ h) (g0 g1 : Vec (2 * h) → Int)
    (hg0 : ∀ x, g0 x = 1 ∨ g0 x = -1) (hg1 : ∀ x, g1 x = 1 ∨ g1 x = -1)
    (τ0 τ1 : Vec (2 * h) → Int) (hτ0 : ∀ a, τ0 a = 1 ∨ τ0 a = -1)
    (hτ1 : ∀ a, τ1 a = 1 ∨ τ1 a = -1) (s B t : Int) (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1)
    (hcap0 : ∀ a, -B ≤ walsh (fun x => g0 x + g1 x) a ∧ walsh (fun x => g0 x + g1 x) a ≤ B)
    (hcap1 : ∀ a, -B ≤ walsh (fun x => g0 x - g1 x) a ∧ walsh (fun x => g0 x - g1 x) a ≤ B)
    (hcong0 : ∀ a, (B - walsh (fun x => g0 x + g1 x) a * τ0 a) % (4 * s) = 0)
    (hcong1 : ∀ a, (B - walsh (fun x => g0 x - g1 x) a * τ1 a) % (4 * s) = 0)
    (hs16 : 16 ≤ s) (hgap : (B - 2) * (B - 2) < 2 * (2 : Int) ^ (2 * h)) :
    (¬ ∃ V : Int, ∀ x, iabs (walsh τ0 x) = 0 ∨ iabs (walsh τ0 x) = V) ∧
      (¬ ∃ V : Int, ∀ x, iabs (walsh τ1 x) = 0 ∨ iabs (walsh τ1 x) = V) := by
  refine ⟨no_plateaued_half0 hh g0 g1 hg0 hg1 τ0 τ1 hτ0 hτ1 s B t hs hB ht hcap0 hcap1
    hcong0 hcong1 hs16 hgap, ?_⟩
  have e1 : (fun x => g0 x + -g1 x) = (fun x => g0 x - g1 x) := funext fun x => by omega
  have e2 : (fun x => g0 x - -g1 x) = (fun x => g0 x + g1 x) := funext fun x => by omega
  exact no_plateaued_half0 hh g0 (fun x => -g1 x) hg0
    (fun x => by show -g1 x = 1 ∨ -g1 x = -1; rcases hg1 x with e | e <;> rw [e] <;> decide) τ1 τ0 hτ1 hτ0 s B t hs hB ht
    (fun a => by have := hcap1 a; rw [← e1] at this; exact this)
    (fun a => by have := hcap0 a; rw [← e2] at this; exact this)
    (fun a => by have := hcong1 a; rw [← e1] at this; exact this)
    (fun a => by have := hcong0 a; rw [← e2] at this; exact this) hs16 hgap

/-! ### Quadratic phases are plateaued (used for the quadratic clause of Corollary 5.2) -/

theorem parSign_add (z w : Int) : parSign (z + w) = parSign z * parSign w := by
  rw [parSign_mul]; unfold parSign
  by_cases h : (z + w) % 2 = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem parSign_congr {z w : Int} (h : (z - w) % 2 = 0) : parSign z = parSign w := by
  unfold parSign
  by_cases hz : z % 2 = 0
  · rw [if_pos hz, if_pos (by omega)]
  · rw [if_neg hz, if_neg (by omega)]

theorem diff_xor_dir {n : Nat} (D : Vec n → Int) (u v y : Vec n) :
    diff (xorVec u v) D y = diff u D y + diff v D (xorVec y u) := by
  unfold diff; rw [xorVec_assoc]; omega

open Classical in
/-- Character sum of an affine exponent: `∑ (-1)^E` is `2^n (-1)^{E(0)}` if `E` is constant
    mod 2 and `0` otherwise. -/
theorem affine_char_sum {n : Nat} (E : Vec n → Int) (hE : DegLe 1 E) :
    sumVecs (fun y => parSign (E y)) =
      if (∀ y, (E y - E zeroVec) % 2 = 0) then (2 : Int) ^ n * parSign (E zeroVec) else 0 := by
  by_cases hR : ∀ y, (E y - E zeroVec) % 2 = 0
  · rw [if_pos hR, sumVecs_congr (fun y => parSign_congr (hR y)), sumVecs_const]
  · rw [if_neg hR]
    obtain ⟨s, hs⟩ := linear_mod2_of_diffs2 (fun y => E y - E zeroVec) (by simp)
      (by
        intro d1 d2 b
        have := diffs_add' [d1, d2] E (fun _ => -E zeroVec) b
        rw [diffs_const [d1, d2] (by simp) _ b, Int.add_zero] at this
        show diffs [d1, d2] (fun y => E y + -E zeroVec) b % 2 = 0
        rw [this]; exact hE [d1, d2] rfl b)
    have e2 : ∀ y, parSign (E y) = parSign (E zeroVec) * sign (dot y s) := by
      intro y
      have hy := hs y
      simp only at hy
      rw [dot_comm]
      unfold parSign
      cases hd : dot s y
      · have h' : (E y - E zeroVec) % 2 = 0 := by rw [hd] at hy; exact hy
        rw [show sign false = 1 from rfl, Int.mul_one]
        by_cases h : E zeroVec % 2 = 0
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · have h' : (E y - E zeroVec) % 2 = 1 := by rw [hd] at hy; exact hy
        rw [show sign true = -1 from rfl]
        by_cases h : E zeroVec % 2 = 0
        · rw [if_pos h, if_neg (by omega)]; rfl
        · rw [if_neg h, if_pos (by omega)]; rfl
    have hs0 : isZeroVec s = false := by
      cases hz : isZeroVec s
      · rfl
      · exfalso; apply hR; intro y
        have hy := hs y
        simp only at hy
        rw [(isZeroVec_true_iff s).mp hz, dot_zero_left] at hy
        exact hy
    rw [sumVecs_congr e2, sumVecs_mul_left, sum_sign_dot_left, hs0]
    simp

open Classical in
/-- **Quadratic Walsh squares take one nonzero value.** For `deg D ≤ 2`, every
    `W_{(-1)^D}(a)²` is `0` or one common value `K` (`K = 2^n |R|`, `R` the radical). -/
theorem quadratic_sq_values {n : Nat} (D : Vec n → Int) (hD : DegLe 2 D) :
    ∃ K : Int, ∀ a, walsh (fun y => parSign (D y)) a * walsh (fun y => parSign (D y)) a = 0 ∨
      walsh (fun y => parSign (D y)) a * walsh (fun y => parSign (D y)) a = K := by
  let R : Vec n → Prop := fun u => ∀ y, (diff u D y - diff u D zeroVec) % 2 = 0
  have hdeg1 : ∀ u, DegLe 1 (diff u D) := fun u ds hl b => hD (u :: ds) (by simp [hl]) b
  have hconv : ∀ u, conv (fun y => parSign (D y)) u =
      if R u then (2 : Int) ^ n * parSign (diff u D zeroVec) else 0 := by
    intro u
    have e : conv (fun y => parSign (D y)) u = sumVecs (fun y => parSign (diff u D y)) := by
      unfold conv; apply sumVecs_congr; intro y; exact parSign_mul _ _
    rw [e, affine_char_sum _ (hdeg1 u)]
  -- closure of the radical
  have hRx : ∀ u v, R u → R v → R (xorVec u v) := by
    intro u v hu hv y
    rw [diff_xor_dir, diff_xor_dir, xorVec_zero_left]
    have h1 := hu y
    have h2 := hv (xorVec y u)
    have h3 := hv u
    omega
  have hRinv : ∀ u v, R v → R (xorVec u v) → R u := by
    intro u v hv huv
    have := hRx _ _ huv hv
    rwa [xorVec_assoc, xorVec_self, xorVec_zero_right] at this
  let ψ : Vec n → Vec n → Int := fun a u => parSign (diff u D zeroVec) * sign (dot a u)
  have hψ : ∀ a u v, R v → ψ a (xorVec u v) = ψ a u * ψ a v := by
    intro a u v hv
    show parSign (diff (xorVec u v) D zeroVec) * sign (dot a (xorVec u v)) =
      parSign (diff u D zeroVec) * sign (dot a u) * (parSign (diff v D zeroVec) * sign (dot a v))
    rw [diff_xor_dir, xorVec_zero_left, parSign_add, dot_xor_right, sign_xor,
      parSign_congr (hv u)]
    int_ring
  have hψpm : ∀ a u, ψ a u = 1 ∨ ψ a u = -1 := by
    intro a u
    show parSign _ * sign _ = 1 ∨ parSign _ * sign _ = -1
    rcases parSign_cases (diff u D zeroVec) with h | h <;> rw [h] <;>
      cases dot a u <;> decide
  let K : Int := (2 : Int) ^ n * sumVecs (fun u => if R u then (1 : Int) else 0)
  refine ⟨K, fun a => ?_⟩
  rw [← walsh_conv]
  let f : Vec n → Int := fun u => if R u then ψ a u else 0
  have hw : walsh (conv (fun y => parSign (D y))) a = (2 : Int) ^ n * sumVecs f := by
    unfold walsh
    rw [← sumVecs_mul_left]; apply sumVecs_congr; intro u
    rw [hconv]
    show _ = (2 : Int) ^ n * (if R u then ψ a u else 0)
    by_cases hu : R u
    · rw [if_pos hu, if_pos hu]; show _ = _ * (_ * _); rw [Int.mul_assoc]
    · rw [if_neg hu, if_neg hu]; simp
  rw [hw]
  by_cases hex : ∃ v, R v ∧ ψ a v = -1
  · obtain ⟨v, hv, hψv⟩ := hex
    have hneg : ∀ u, f (xorVec u v) = -f u := by
      intro u
      show (if R (xorVec u v) then ψ a (xorVec u v) else 0) = -(if R u then ψ a u else 0)
      by_cases hu : R u
      · rw [if_pos (hRx _ _ hu hv), if_pos hu, hψ a u v hv, hψv]; int_ring
      · rw [if_neg (fun h => hu (hRinv _ _ hv h)), if_neg hu]; rfl
    have hsh := sumVecs_xor_shift v f
    rw [sumVecs_congr hneg, sumVecs_neg] at hsh
    left
    have : sumVecs f = 0 := by omega
    rw [this, Int.mul_zero]
  · right
    show _ = (2 : Int) ^ n * _
    congr 1; apply sumVecs_congr; intro u
    show (if R u then ψ a u else 0) = _
    by_cases hu : R u
    · rw [if_pos hu, if_pos hu]
      rcases hψpm a u with h | h
      · exact h
      · exact absurd ⟨u, hu, h⟩ hex
    · rw [if_neg hu, if_neg hu]

theorem eq_of_sq_eq {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) : x = y := by
  apply Classical.byContradiction; intro hne
  rcases Int.lt_or_gt_of_ne hne with hl | hl
  · have a1 : x * x ≤ x * y := Int.mul_le_mul_of_nonneg_left (by omega) hx
    have a2 : x * y < y * y := Int.mul_lt_mul_of_pos_right hl (by omega)
    omega
  · have a1 : y * y ≤ y * x := Int.mul_le_mul_of_nonneg_left (by omega) hy
    have a2 : y * x < x * x := Int.mul_lt_mul_of_pos_right hl (by omega)
    omega

/-- **Quadratic phases are plateaued**: `|W_{(-1)^D}| ∈ {0, V}` for `deg D ≤ 2`. -/
theorem quadratic_plateaued {n : Nat} (D : Vec n → Int) (hD : DegLe 2 D) :
    ∃ V : Int, ∀ a, iabs (walsh (fun y => parSign (D y)) a) = 0 ∨
      iabs (walsh (fun y => parSign (D y)) a) = V := by
  obtain ⟨K, hK⟩ := quadratic_sq_values D hD
  generalize walsh (fun y => parSign (D y)) = W at hK ⊢
  have hz : ∀ a, W a * W a = 0 → iabs (W a) = 0 := by
    intro a h
    rcases Int.mul_eq_zero.mp h with h | h <;> rw [h] <;> rfl
  by_cases hex : ∃ a0, W a0 * W a0 ≠ 0
  · obtain ⟨a0, ha0⟩ := hex
    have hK0 : W a0 * W a0 = K := (hK a0).resolve_left ha0
    refine ⟨iabs (W a0), fun a => ?_⟩
    rcases hK a with h | h
    · exact Or.inl (hz a h)
    · right
      apply eq_of_sq_eq (iabs_nonneg _) (iabs_nonneg _)
      rw [iabs_sq, iabs_sq, h, hK0]
  · refine ⟨0, fun a => Or.inl (hz a ?_)⟩
    apply Classical.byContradiction; intro h; exact hex ⟨a, h⟩

/-- **Corollary 5.2, quadratic clause.** In the setting of `no_plateaued_hyperplane`, neither
    restricted phase is quadratic. -/
theorem no_quadratic_hyperplane {h : Nat} (hh : 5 ≤ h) (g0 g1 : Vec (2 * h) → Int)
    (hg0 : ∀ x, g0 x = 1 ∨ g0 x = -1) (hg1 : ∀ x, g1 x = 1 ∨ g1 x = -1)
    (τ0 τ1 : Vec (2 * h) → Int) (hτ0 : ∀ a, τ0 a = 1 ∨ τ0 a = -1)
    (hτ1 : ∀ a, τ1 a = 1 ∨ τ1 a = -1) (s B t : Int) (hs : 0 < s) (hB : B = s * t)
    (ht : t % 2 = 1)
    (hcap0 : ∀ a, -B ≤ walsh (fun x => g0 x + g1 x) a ∧ walsh (fun x => g0 x + g1 x) a ≤ B)
    (hcap1 : ∀ a, -B ≤ walsh (fun x => g0 x - g1 x) a ∧ walsh (fun x => g0 x - g1 x) a ≤ B)
    (hcong0 : ∀ a, (B - walsh (fun x => g0 x + g1 x) a * τ0 a) % (4 * s) = 0)
    (hcong1 : ∀ a, (B - walsh (fun x => g0 x - g1 x) a * τ1 a) % (4 * s) = 0)
    (hs16 : 16 ≤ s) (hgap : (B - 2) * (B - 2) < 2 * (2 : Int) ^ (2 * h)) :
    (¬ ∃ D : Vec (2 * h) → Int, DegLe 2 D ∧ ∀ a, τ0 a = parSign (D a)) ∧
      (¬ ∃ D : Vec (2 * h) → Int, DegLe 2 D ∧ ∀ a, τ1 a = parSign (D a)) := by
  obtain ⟨n0, n1⟩ := no_plateaued_hyperplane hh g0 g1 hg0 hg1 τ0 τ1 hτ0 hτ1 s B t hs hB ht
    hcap0 hcap1 hcong0 hcong1 hs16 hgap
  constructor
  · rintro ⟨D, hD, hτ⟩
    have e : τ0 = fun y => parSign (D y) := funext hτ
    subst e
    exact n0 (quadratic_plateaued D hD)
  · rintro ⟨D, hD, hτ⟩
    have e : τ1 = fun y => parSign (D y) := funext hτ
    subst e
    exact n1 (quadratic_plateaued D hD)

/-! ### 9.37 Theorem 6.4: the quadratic peak-location map -/

/-! ### Theorem 6.4: the peak-location map of an active cubic cube -/

/-- The local `3`-bit table with entries `b_{xyz}` at index `x + 2y + 4z`. -/
def tbl3 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Vec 3) : Bool :=
  match x 0, x 1, x 2 with
  | false, false, false => b0 | true, false, false => b1
  | false, true, false => b2 | true, true, false => b3
  | false, false, true => b4 | true, false, true => b5
  | false, true, true => b6 | true, true, true => b7

def mk3 (u v w : Bool) : Vec 3 := fun i => if i.val = 0 then u else if i.val = 1 then v else w

/-- Exceptional (magnitude-six) frequency of a local cube from its table:
    `c = (b₁ + a₁₂a₁₃, b₂ + a₁₂a₂₃, b₃ + a₁₃a₂₃)` with `b_i`, `a_ij` the first and second
    local derivatives at the origin. -/
def cubePeak (b0 b1 b2 b3 b4 _b5 b6 _b7 : Bool) : Vec 3 :=
  let a12 := xor (xor b3 b1) (xor b2 b0)
  let a13 := xor (xor _b5 b1) (xor b4 b0)
  let a23 := xor (xor b6 b2) (xor b4 b0)
  mk3 (xor (xor b1 b0) (a12 && a13)) (xor (xor b2 b0) (a12 && a23)) (xor (xor b4 b0) (a13 && a23))

/-- Finite check over all `2^8` local tables of odd weight: the peak sits at `cubePeak`. -/
theorem cube_peak_tbl : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    ((if b0 then (1 : Int) else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
      (if b6 then 1 else 0) + (if b7 then 1 else 0)) % 2 = 1 →
    walshBool (tbl3 b0 b1 b2 b3 b4 b5 b6 b7) (cubePeak b0 b1 b2 b3 b4 b5 b6 b7) *
      walshBool (tbl3 b0 b1 b2 b3 b4 b5 b6 b7) (cubePeak b0 b1 b2 b3 b4 b5 b6 b7) = 36 := by
  decide

def comb3 {n : Nat} (e1 e2 e3 : Vec n) (y : Vec 3) : Vec n :=
  fun i => xor (xor (y 0 && e1 i) (y 1 && e2 i)) (y 2 && e3 i)

/-- The local restriction `P_z(y) = P(z + y₁e₁ + y₂e₂ + y₃e₃)` (mod 2). -/
def locCube {n : Nat} (P : Vec n → Int) (e1 e2 e3 z : Vec n) : Vec 3 → Bool :=
  fun y => decide (P (xorVec z (comb3 e1 e2 e3 y)) % 2 = 1)

/-- The peak-location map `c(z)`. -/
def peakMap {n : Nat} (P : Vec n → Int) (e1 e2 e3 z : Vec n) : Vec 3 :=
  let B := fun u v w => locCube P e1 e2 e3 z (mk3 u v w)
  cubePeak (B false false false) (B true false false) (B false true false) (B true true false)
    (B false false true) (B true false true) (B false true true) (B true true true)

theorem vec3_eta (x : Vec 3) : x = mk3 (x 0) (x 1) (x 2) := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

theorem locCube_tbl {n : Nat} (P : Vec n → Int) (e1 e2 e3 z : Vec n) :
    locCube P e1 e2 e3 z =
      tbl3 (locCube P e1 e2 e3 z (mk3 false false false)) (locCube P e1 e2 e3 z (mk3 true false false))
        (locCube P e1 e2 e3 z (mk3 false true false)) (locCube P e1 e2 e3 z (mk3 true true false))
        (locCube P e1 e2 e3 z (mk3 false false true)) (locCube P e1 e2 e3 z (mk3 true false true))
        (locCube P e1 e2 e3 z (mk3 false true true)) (locCube P e1 e2 e3 z (mk3 true true true)) := by
  funext x
  rw [vec3_eta x]
  generalize x 0 = a; generalize x 1 = b; generalize x 2 = c
  cases a <;> cases b <;> cases c <;> rfl

section points
variable {n : Nat} (e1 e2 e3 z : Vec n)
theorem pt000 : xorVec z (comb3 e1 e2 e3 (mk3 false false false)) = z := by
  funext i; simp only [xorVec, comb3, mk3]; cases z i <;> rfl
theorem pt100 : xorVec z (comb3 e1 e2 e3 (mk3 true false false)) = xorVec z e1 := by
  funext i; simp only [xorVec, comb3, mk3]; cases z i <;> cases e1 i <;> rfl
theorem pt010 : xorVec z (comb3 e1 e2 e3 (mk3 false true false)) = xorVec z e2 := by
  funext i; simp only [xorVec, comb3, mk3]; cases z i <;> cases e2 i <;> rfl
theorem pt110 : xorVec z (comb3 e1 e2 e3 (mk3 true true false)) = xorVec (xorVec z e2) e1 := by
  funext i; simp only [xorVec, comb3, mk3]; cases z i <;> cases e1 i <;> cases e2 i <;> rfl
theorem pt001 : xorVec z (comb3 e1 e2 e3 (mk3 false false true)) = xorVec z e3 := by
  funext i; simp only [xorVec, comb3, mk3]; cases z i <;> cases e3 i <;> rfl
theorem pt101 : xorVec z (comb3 e1 e2 e3 (mk3 true false true)) = xorVec (xorVec z e3) e1 := by
  funext i; simp only [xorVec, comb3, mk3]; cases z i <;> cases e1 i <;> cases e3 i <;> rfl
theorem pt011 : xorVec z (comb3 e1 e2 e3 (mk3 false true true)) = xorVec (xorVec z e3) e2 := by
  funext i; simp only [xorVec, comb3, mk3]; cases z i <;> cases e2 i <;> cases e3 i <;> rfl
theorem pt111 : xorVec z (comb3 e1 e2 e3 (mk3 true true true)) =
    xorVec (xorVec (xorVec z e3) e2) e1 := by
  funext i; simp only [xorVec, comb3, mk3]
  cases z i <;> cases e1 i <;> cases e2 i <;> cases e3 i <;> rfl
end points

theorem bit_int (p : Int) : (if decide (p % 2 = 1) then (1 : Int) else 0) = p % 2 := by
  by_cases h : p % 2 = 1
  · rw [decide_eq_true h]; simp [h]
  · rw [decide_eq_false h]; simp; omega

def cb {n : Nat} (P : Vec n → Int) (e1 e2 e3 z : Vec n) (u v w : Bool) : Bool :=
  locCube P e1 e2 e3 z (mk3 u v w)

section cbs
variable {n : Nat} (P : Vec n → Int) (e1 e2 e3 z : Vec n)
theorem cb_fff : (if cb P e1 e2 e3 z false false false then (1 : Int) else 0) = P z % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 false false false))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt000, bit_int]
theorem cb_tff : (if cb P e1 e2 e3 z true false false then (1 : Int) else 0) =
    P (xorVec z e1) % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 true false false))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt100, bit_int]
theorem cb_ftf : (if cb P e1 e2 e3 z false true false then (1 : Int) else 0) =
    P (xorVec z e2) % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 false true false))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt010, bit_int]
theorem cb_ttf : (if cb P e1 e2 e3 z true true false then (1 : Int) else 0) =
    P (xorVec (xorVec z e2) e1) % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 true true false))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt110, bit_int]
theorem cb_fft : (if cb P e1 e2 e3 z false false true then (1 : Int) else 0) =
    P (xorVec z e3) % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 false false true))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt001, bit_int]
theorem cb_tft : (if cb P e1 e2 e3 z true false true then (1 : Int) else 0) =
    P (xorVec (xorVec z e3) e1) % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 true false true))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt101, bit_int]
theorem cb_ftt : (if cb P e1 e2 e3 z false true true then (1 : Int) else 0) =
    P (xorVec (xorVec z e3) e2) % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 false true true))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt011, bit_int]
theorem cb_ttt : (if cb P e1 e2 e3 z true true true then (1 : Int) else 0) =
    P (xorVec (xorVec (xorVec z e3) e2) e1) % 2 := by
  show (if decide (P (xorVec z (comb3 e1 e2 e3 (mk3 true true true))) % 2 = 1) then (1 : Int)
    else 0) = _; rw [pt111, bit_int]
end cbs

theorem diffs3_expand {n : Nat} (P : Vec n → Int) (e1 e2 e3 a : Vec n) :
    diffs [e1, e2, e3] P a = P a - P (xorVec a e1) - (P (xorVec a e2) - P (xorVec (xorVec a e2) e1)) -
      (P (xorVec a e3) - P (xorVec (xorVec a e3) e1) -
        (P (xorVec (xorVec a e3) e2) - P (xorVec (xorVec (xorVec a e3) e2) e1))) := rfl

/-- **Theorem 6.4, peak location.** If `deg P ≤ 3` and the third derivative along `e₁, e₂, e₃`
    is odd, every local cube `P_z` has its magnitude-six Walsh coefficient at `c(z)`. -/
theorem peak_location {n : Nat} (P : Vec n → Int) (hP : DegLe 3 P) (e1 e2 e3 : Vec n)
    (hact : diffs [e1, e2, e3] P zeroVec % 2 = 1) (z : Vec n) :
    walshBool (locCube P e1 e2 e3 z) (peakMap P e1 e2 e3 z) *
      walshBool (locCube P e1 e2 e3 z) (peakMap P e1 e2 e3 z) = 36 := by
  have hz : diffs [e1, e2, e3] P z % 2 = 1 := by
    have h4 := hP [e1, e2, e3, z] rfl zeroVec
    have e : diffs [e1, e2, e3, z] P zeroVec =
        diffs [e1, e2, e3] P zeroVec - diffs [e1, e2, e3] P (xorVec zeroVec z) := rfl
    rw [e, xorVec_zero_left] at h4; omega
  rw [diffs3_expand] at hz
  have q0 := cb_fff P e1 e2 e3 z
  have q1 := cb_tff P e1 e2 e3 z
  have q2 := cb_ftf P e1 e2 e3 z
  have q3 := cb_ttf P e1 e2 e3 z
  have q4 := cb_fft P e1 e2 e3 z
  have q5 := cb_tft P e1 e2 e3 z
  have q6 := cb_ftt P e1 e2 e3 z
  have q7 := cb_ttt P e1 e2 e3 z
  have hloc := locCube_tbl P e1 e2 e3 z
  show walshBool (locCube P e1 e2 e3 z) (cubePeak (cb P e1 e2 e3 z false false false)
    (cb P e1 e2 e3 z true false false) (cb P e1 e2 e3 z false true false)
    (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z false false true)
    (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z false true true)
    (cb P e1 e2 e3 z true true true)) * walshBool (locCube P e1 e2 e3 z) (cubePeak
    (cb P e1 e2 e3 z false false false)
    (cb P e1 e2 e3 z true false false) (cb P e1 e2 e3 z false true false)
    (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z false false true)
    (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z false true true)
    (cb P e1 e2 e3 z true true true)) = 36
  change locCube P e1 e2 e3 z = tbl3 (cb P e1 e2 e3 z false false false)
    (cb P e1 e2 e3 z true false false) (cb P e1 e2 e3 z false true false)
    (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z false false true)
    (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z false true true)
    (cb P e1 e2 e3 z true true true) at hloc
  generalize cb P e1 e2 e3 z false false false = b0 at q0 hloc ⊢
  generalize cb P e1 e2 e3 z true false false = b1 at q1 hloc ⊢
  generalize cb P e1 e2 e3 z false true false = b2 at q2 hloc ⊢
  generalize cb P e1 e2 e3 z true true false = b3 at q3 hloc ⊢
  generalize cb P e1 e2 e3 z false false true = b4 at q4 hloc ⊢
  generalize cb P e1 e2 e3 z true false true = b5 at q5 hloc ⊢
  generalize cb P e1 e2 e3 z false true true = b6 at q6 hloc ⊢
  generalize cb P e1 e2 e3 z true true true = b7 at q7 hloc ⊢
  rw [hloc]
  apply cube_peak_tbl
  omega

theorem ind_xor2 (a b : Bool) :
    (if xor a b then (1 : Int) else 0) = ((if a then 1 else 0) + (if b then 1 else 0)) % 2 := by
  cases a <;> cases b <;> decide
theorem ind_xor4 (a b c d : Bool) :
    (if xor (xor a b) (xor c d) then (1 : Int) else 0) =
      ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
        (if d then 1 else 0)) % 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem ind_xor_and (u v w : Bool) :
    (if xor u (v && w) then (1 : Int) else 0) =
      ((if u then 1 else 0) + (if v then 1 else 0) * (if w then 1 else 0)) % 2 := by
  cases u <;> cases v <;> cases w <;> decide
theorem mul_par {x y x' y' : Int} (hx : x % 2 = x' % 2) (hy : y % 2 = y' % 2) :
    (x * y) % 2 = (x' * y') % 2 := by
  rw [Int.mul_emod, hx, hy, ← Int.mul_emod]

theorem degLe_diff_of {n r : Nat} {P : Vec n → Int} (hP : DegLe (r + 1) P) (d : Vec n) :
    DegLe r (diff d P) := fun ds hl a => hP (d :: ds) (by simp [hl]) a

/-- **Theorem 6.4, degree of the peak-location map.** Each coordinate of `c(z)` has degree at
    most two in `z` (for `deg P ≤ 3`): it is `b_i + a_ij a_ik` with `b_i` a first derivative
    (degree `≤ 2`) and `a_ij` second derivatives (affine). -/
theorem peakMap_degree {n : Nat} (P : Vec n → Int) (hP : DegLe 3 P) (e1 e2 e3 : Vec n)
    (i : Fin 3) : DegLe 2 (fun z => if peakMap P e1 e2 e3 z i then (1 : Int) else 0) := by
  have d1 : ∀ d, DegLe 2 (diff d P) := fun d => degLe_diff_of hP d
  have d2 : ∀ d d', DegLe 1 (diff d' (diff d P)) := fun d d' => degLe_diff_of (d1 d) d'
  have core : ∀ (i0 j0 k0 : Vec n) (f : Vec n → Bool),
      (∀ z, ∃ X Y : Int, (if f z then (1 : Int) else 0) =
          ((P z % 2 + P (xorVec z i0) % 2) + X * Y) % 2 ∧
        X % 2 = (P z - P (xorVec z i0) - (P (xorVec z j0) - P (xorVec (xorVec z j0) i0))) % 2 ∧
        Y % 2 = (P z - P (xorVec z i0) - (P (xorVec z k0) - P (xorVec (xorVec z k0) i0))) % 2) →
      DegLe 2 (fun z => if f z then (1 : Int) else 0) := by
    intro i0 j0 k0 f hf
    apply degLe_congr (f := fun z => diff i0 P z + diff j0 (diff i0 P) z * diff k0 (diff i0 P) z)
      _ (degLe_add (d1 i0) (degLe_eq (degLe_mul (d2 i0 j0) (d2 i0 k0)) rfl))
    intro z
    show (diff i0 P z + diff j0 (diff i0 P) z * diff k0 (diff i0 P) z -
      (if f z then (1 : Int) else 0)) % 2 = 0
    obtain ⟨X, Y, h1, h2, h3⟩ := hf z
    rw [h1]
    have e1 : diff i0 P z = P z - P (xorVec z i0) := rfl
    have e2 : diff j0 (diff i0 P) z =
        P z - P (xorVec z i0) - (P (xorVec z j0) - P (xorVec (xorVec z j0) i0)) := rfl
    have e3 : diff k0 (diff i0 P) z =
        P z - P (xorVec z i0) - (P (xorVec z k0) - P (xorVec (xorVec z k0) i0)) := rfl
    rw [e1, e2, e3]
    have hm := mul_par h2.symm h3.symm
    omega
  have sw : ∀ z (a b : Vec n), xorVec (xorVec z a) b = xorVec (xorVec z b) a := by
    intro z a b; rw [xorVec_assoc, xorVec_comm a b, ← xorVec_assoc]
  match i with
  | ⟨0, _⟩ =>
    apply core e1 e2 e3
    intro z
    refine ⟨if xor (xor (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z true false false))
        (xor (cb P e1 e2 e3 z false true false) (cb P e1 e2 e3 z false false false)) then 1 else 0,
      if xor (xor (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z true false false))
        (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)) then 1 else 0,
      ?_, ?_, ?_⟩
    · show (if xor (xor (cb P e1 e2 e3 z true false false) (cb P e1 e2 e3 z false false false))
        (xor (xor (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z true false false))
          (xor (cb P e1 e2 e3 z false true false) (cb P e1 e2 e3 z false false false)) &&
         xor (xor (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z true false false))
          (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)))
        then (1 : Int) else 0) = _
      rw [ind_xor_and, ind_xor2 (cb P e1 e2 e3 z true false false)
        (cb P e1 e2 e3 z false false false), cb_tff, cb_fff]
      omega
    · rw [ind_xor4, cb_ttf, cb_tff, cb_ftf, cb_fff]; omega
    · rw [ind_xor4, cb_tft, cb_tff, cb_fft, cb_fff]; omega
  | ⟨1, _⟩ =>
    apply core e2 e1 e3
    intro z
    refine ⟨if xor (xor (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z true false false))
        (xor (cb P e1 e2 e3 z false true false) (cb P e1 e2 e3 z false false false)) then 1 else 0,
      if xor (xor (cb P e1 e2 e3 z false true true) (cb P e1 e2 e3 z false true false))
        (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)) then 1 else 0,
      ?_, ?_, ?_⟩
    · show (if xor (xor (cb P e1 e2 e3 z false true false) (cb P e1 e2 e3 z false false false))
        (xor (xor (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z true false false))
          (xor (cb P e1 e2 e3 z false true false) (cb P e1 e2 e3 z false false false)) &&
         xor (xor (cb P e1 e2 e3 z false true true) (cb P e1 e2 e3 z false true false))
          (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)))
        then (1 : Int) else 0) = _
      rw [ind_xor_and, ind_xor2 (cb P e1 e2 e3 z false true false)
        (cb P e1 e2 e3 z false false false), cb_ftf, cb_fff]
      omega
    · rw [ind_xor4, cb_ttf, cb_tff, cb_ftf, cb_fff, sw z e1 e2]; omega
    · rw [ind_xor4, cb_ftt, cb_ftf, cb_fft, cb_fff]; omega
  | ⟨2, _⟩ =>
    apply core e3 e1 e2
    intro z
    refine ⟨if xor (xor (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z true false false))
        (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)) then 1 else 0,
      if xor (xor (cb P e1 e2 e3 z false true true) (cb P e1 e2 e3 z false true false))
        (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)) then 1 else 0,
      ?_, ?_, ?_⟩
    · show (if xor (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false))
        (xor (xor (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z true false false))
          (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)) &&
         xor (xor (cb P e1 e2 e3 z false true true) (cb P e1 e2 e3 z false true false))
          (xor (cb P e1 e2 e3 z false false true) (cb P e1 e2 e3 z false false false)))
        then (1 : Int) else 0) = _
      rw [ind_xor_and, ind_xor2 (cb P e1 e2 e3 z false false true)
        (cb P e1 e2 e3 z false false false), cb_fft, cb_fff]
      omega
    · rw [ind_xor4, cb_tft, cb_tff, cb_fft, cb_fff, sw z e1 e3]; omega
    · rw [ind_xor4, cb_ftt, cb_ftf, cb_fft, cb_fff, sw z e2 e3]; omega

/-! ### 9.38 Proposition 6.5: propagation across active direction spaces -/

/-! ### Proposition 6.5 (propagation across active direction spaces) -/

open Classical in
/-- Explicit form of `quadratic_sq_values`: the common value is `2^n |R|`, `R` the radical. -/
theorem quadratic_sq_explicit {n : Nat} (D : Vec n → Int) (hD : DegLe 2 D) (a : Vec n) :
    walsh (fun y => parSign (D y)) a * walsh (fun y => parSign (D y)) a = 0 ∨
      walsh (fun y => parSign (D y)) a * walsh (fun y => parSign (D y)) a =
        (2 : Int) ^ n * sumVecs (fun u =>
          if (∀ y, (diff u D y - diff u D zeroVec) % 2 = 0) then (1 : Int) else 0) := by
  let R : Vec n → Prop := fun u => ∀ y, (diff u D y - diff u D zeroVec) % 2 = 0
  have hdeg1 : ∀ u, DegLe 1 (diff u D) := fun u ds hl b => hD (u :: ds) (by simp [hl]) b
  have hconv : ∀ u, conv (fun y => parSign (D y)) u =
      if R u then (2 : Int) ^ n * parSign (diff u D zeroVec) else 0 := by
    intro u
    have e : conv (fun y => parSign (D y)) u = sumVecs (fun y => parSign (diff u D y)) := by
      unfold conv; apply sumVecs_congr; intro y; exact parSign_mul _ _
    rw [e, affine_char_sum _ (hdeg1 u)]
  -- closure of the radical
  have hRx : ∀ u v, R u → R v → R (xorVec u v) := by
    intro u v hu hv y
    rw [diff_xor_dir, diff_xor_dir, xorVec_zero_left]
    have h1 := hu y
    have h2 := hv (xorVec y u)
    have h3 := hv u
    omega
  have hRinv : ∀ u v, R v → R (xorVec u v) → R u := by
    intro u v hv huv
    have := hRx _ _ huv hv
    rwa [xorVec_assoc, xorVec_self, xorVec_zero_right] at this
  let ψ : Vec n → Vec n → Int := fun a u => parSign (diff u D zeroVec) * sign (dot a u)
  have hψ : ∀ a u v, R v → ψ a (xorVec u v) = ψ a u * ψ a v := by
    intro a u v hv
    show parSign (diff (xorVec u v) D zeroVec) * sign (dot a (xorVec u v)) =
      parSign (diff u D zeroVec) * sign (dot a u) * (parSign (diff v D zeroVec) * sign (dot a v))
    rw [diff_xor_dir, xorVec_zero_left, parSign_add, dot_xor_right, sign_xor,
      parSign_congr (hv u)]
    int_ring
  have hψpm : ∀ a u, ψ a u = 1 ∨ ψ a u = -1 := by
    intro a u
    show parSign _ * sign _ = 1 ∨ parSign _ * sign _ = -1
    rcases parSign_cases (diff u D zeroVec) with h | h <;> rw [h] <;>
      cases dot a u <;> decide
  rw [← walsh_conv]
  let f : Vec n → Int := fun u => if R u then ψ a u else 0
  have hw : walsh (conv (fun y => parSign (D y))) a = (2 : Int) ^ n * sumVecs f := by
    unfold walsh
    rw [← sumVecs_mul_left]; apply sumVecs_congr; intro u
    rw [hconv]
    show _ = (2 : Int) ^ n * (if R u then ψ a u else 0)
    by_cases hu : R u
    · rw [if_pos hu, if_pos hu]; show _ = _ * (_ * _); rw [Int.mul_assoc]
    · rw [if_neg hu, if_neg hu]; simp
  rw [hw]
  by_cases hex : ∃ v, R v ∧ ψ a v = -1
  · obtain ⟨v, hv, hψv⟩ := hex
    have hneg : ∀ u, f (xorVec u v) = -f u := by
      intro u
      show (if R (xorVec u v) then ψ a (xorVec u v) else 0) = -(if R u then ψ a u else 0)
      by_cases hu : R u
      · rw [if_pos (hRx _ _ hu hv), if_pos hu, hψ a u v hv, hψv]; int_ring
      · rw [if_neg (fun h => hu (hRinv _ _ hv h)), if_neg hu]; rfl
    have hsh := sumVecs_xor_shift v f
    rw [sumVecs_congr hneg, sumVecs_neg] at hsh
    left
    have : sumVecs f = 0 := by omega
    rw [this, Int.mul_zero]
  · right
    show _ = (2 : Int) ^ n * _
    congr 1; apply sumVecs_congr; intro u
    show (if R u then ψ a u else 0) = _
    by_cases hu : R u
    · rw [if_pos hu, if_pos hu]
      rcases hψpm a u with h | h
      · exact h
      · exact absurd ⟨u, hu, h⟩ hex
    · rw [if_neg hu, if_neg hu]


theorem int_sq_ne_odd_pow (z : Int) (k : Nat) : z * z ≠ (2 : Int) ^ (2 * k + 1) := by
  intro h
  apply odd_two_pow_ne_sq k z.natAbs
  have h1 : ((z.natAbs * z.natAbs : Nat) : Int) = ((2 ^ (2 * k + 1) : Nat) : Int) := by
    rw [Int.natAbs_mul_self, h, Int.natCast_pow]; rfl
  exact Int.ofNat_inj.mp h1

theorem parSign_sq (z : Int) : parSign z * parSign z = 1 := by
  rw [parSign_mul, Int.sub_self]; rfl

theorem two_pow_le_of_lt {a b : Nat} (h : (2 : Int) ^ a < (2 : Int) ^ b) : a < b := by
  apply Classical.byContradiction; intro hn
  have := Int.le_of_dvd (two_pow_pos a) (two_pow_dvd_of_le (a := b) (b := a) (by omega))
  omega

/-- In odd dimension some nonzero direction has nonzero autocorrelation (no bent sign). -/
theorem exists_autoc_ne_zero {m : Nat} (τ : Vec (2 * m + 1) → Int)
    (hτ : ∀ y, τ y * τ y = 1) : ∃ h, h ≠ zeroVec ∧ conv τ h ≠ 0 := by
  apply Classical.byContradiction; intro hno
  have hc : ∀ h, conv τ h = if isZeroVec h then (2 : Int) ^ (2 * m + 1) else 0 := by
    intro h
    by_cases hz : isZeroVec h = true
    · rw [if_pos hz, (isZeroVec_true_iff h).mp hz]
      unfold conv
      rw [sumVecs_congr (fun y => show τ y * τ (xorVec y zeroVec) = 1 by
        rw [xorVec_zero_right]; exact hτ y), sumVecs_const, Int.mul_one]
    · rw [if_neg hz]
      apply Classical.byContradiction; intro hne
      apply hno; refine ⟨h, fun e => hz (by rw [e]; exact isZeroVec_zero), hne⟩
  have hw := walsh_conv τ zeroVec
  have e1 : ∀ h, conv τ h * sign (dot zeroVec h) =
      if isZeroVec h then (2 : Int) ^ (2 * m + 1) else 0 := by
    intro h; rw [hc h, dot_zero_left]; show _ * (1 : Int) = _; rw [Int.mul_one]
  have e : walsh (conv τ) zeroVec = (2 : Int) ^ (2 * m + 1) := by
    unfold walsh
    rw [sumVecs_congr e1, sumVecs_delta_fun (fun _ => (2 : Int) ^ (2 * m + 1))]
  rw [e] at hw
  exact int_sq_ne_odd_pow _ m hw.symm

open Classical in
/-- **Radical bound.** For a quadratic `D` on an odd number `n` of variables with nonzero
    character sum `A = ∑ (-1)^D` and `2|A| < N`, the radical has at most `N/16` points
    (polar rank ≥ 4). -/
theorem radical_le_sixteenth {n : Nat} (hn : n % 2 = 1) (D : Vec n → Int) (hD : DegLe 2 D)
    (hA : sumVecs (fun y => parSign (D y)) ≠ 0)
    (hdir : 2 * iabs (sumVecs (fun y => parSign (D y))) < (2 : Int) ^ n) :
    16 * sumVecs (fun u => if (∀ y, (diff u D y - diff u D zeroVec) % 2 = 0) then (1 : Int) else 0)
      ≤ (2 : Int) ^ n := by
  have hW0 : walsh (fun y => parSign (D y)) zeroVec = sumVecs (fun y => parSign (D y)) := by
    show sumVecs _ = _; apply sumVecs_congr; intro x
    rw [dot_zero_left]; show _ * (1 : Int) = _; rw [Int.mul_one]
  have hsq := quadratic_sq_explicit D hD
  generalize hrad : sumVecs (fun u =>
    if (∀ y, (diff u D y - diff u D zeroVec) % 2 = 0) then (1 : Int) else 0) = rad at hsq ⊢
  have hrad1 : 1 ≤ rad := by
    rw [← hrad]
    have := sumVecs_ge_single (fun u : Vec n =>
      if (∀ y, (diff u D y - diff u D zeroVec) % 2 = 0) then (1 : Int) else 0)
      (fun u => by dsimp only; split <;> omega) zeroVec
    rw [if_pos (fun y => by
      show (D y - D (xorVec y zeroVec) - (D zeroVec - D (xorVec zeroVec zeroVec))) % 2 = 0
      rw [xorVec_zero_right, xorVec_zero_right]; omega)] at this
    exact this
  generalize hWdef : walsh (fun y => parSign (D y)) = W at hsq hW0
  have hN := two_pow_pos n
  have hK : 0 < (2 : Int) ^ n * rad := Int.mul_pos hN (by omega)
  have hpar : sumVecs (fun a => W a * W a) = (2 : Int) ^ n * (2 : Int) ^ n := by
    rw [← hWdef, walsh_parseval]; congr 1
    rw [sumVecs_congr (fun y => parSign_sq (D y)), sumVecs_const, Int.mul_one]
  have hpt : ∀ a, W a * W a = (2 : Int) ^ n * rad *
      (if W a * W a = (2 : Int) ^ n * rad then 1 else 0) := by
    intro a
    rcases hsq a with h | h
    · rw [h, if_neg (by omega), Int.mul_zero]
    · rw [if_pos h, Int.mul_one, h]
  rw [sumVecs_congr hpt, sumVecs_mul_left, ← int_pow_add] at hpar
  obtain ⟨j, hj⟩ := dvd_two_pow_eq _ _ hK ⟨_, hpar.symm⟩
  obtain ⟨i, hi⟩ := dvd_two_pow_eq j rad (by omega) ⟨(2 : Int) ^ n, by rw [← hj, Int.mul_comm]⟩
  have hA2 : W zeroVec * W zeroVec = (2 : Int) ^ (n + i) := by
    rcases hsq zeroVec with h | h
    · exfalso; apply hA; rw [← hW0]
      rcases Int.mul_eq_zero.mp h with h' | h' <;> exact h'
    · rw [h, hi, int_pow_add]
  have hpar_i : (n + i) % 2 = 0 := by
    apply Classical.byContradiction; intro hodd
    have := int_sq_ne_odd_pow (W zeroVec) ((n + i) / 2)
    rw [show 2 * ((n + i) / 2) + 1 = n + i by omega] at this
    exact this hA2
  rw [hW0] at hA2
  generalize sumVecs (fun y => parSign (D y)) = A at hA2 hdir
  have h0 := iabs_nonneg A
  have a1 : (2 * iabs A) * (2 * iabs A) ≤ (2 * iabs A) * (2 : Int) ^ n :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have a2 : (2 * iabs A) * (2 : Int) ^ n < (2 : Int) ^ n * (2 : Int) ^ n :=
    Int.mul_lt_mul_of_pos_right hdir hN
  rw [mul_lit 2 2 (iabs A) (iabs A), iabs_sq, hA2] at a1
  have hlt : (2 : Int) ^ (2 + (n + i)) < (2 : Int) ^ (n + n) := by
    rw [int_pow_add, int_pow_add (2 : Int) n n]
    show 4 * _ < _; omega
  have hlt' := two_pow_le_of_lt hlt
  rw [hi]
  have e16 : (16 : Int) * (2 : Int) ^ i = (2 : Int) ^ (4 + i) := by
    rw [int_pow_add]; rfl
  rw [e16]
  exact Int.le_of_dvd (two_pow_pos _) (two_pow_dvd_of_le (by omega))

open Classical in
/-- **Pair count.** For `deg P ≤ 3`, a direction `h`, and `D = Δ_h P`, the number of ordered
    pairs `(u, v)` with `T(h, u, v) = D_h D_u D_v P = 1` is `N (N - |Rad D|) / 2`. -/
theorem active_pair_count {n : Nat} (P : Vec n → Int) (hP : DegLe 3 P) (h : Vec n) :
    2 * sumVecs (fun u => sumVecs (fun v => if diffs [h, u, v] P zeroVec % 2 = 1 then (1 : Int)
      else 0)) = (2 : Int) ^ n * ((2 : Int) ^ n - sumVecs (fun u =>
        if (∀ y, (diff u (diff h P) y - diff u (diff h P) zeroVec) % 2 = 0) then (1 : Int)
        else 0)) := by
  have hrow : ∀ u, 2 * sumVecs (fun v => if diffs [h, u, v] P zeroVec % 2 = 1 then (1 : Int)
      else 0) = (2 : Int) ^ n - (2 : Int) ^ n *
        (if (∀ y, (diff u (diff h P) y - diff u (diff h P) zeroVec) % 2 = 0) then (1 : Int)
          else 0) := by
    intro u
    let E := diff u (diff h P)
    have hE : DegLe 1 E := degLe_diff_of (degLe_diff_of hP h) u
    have hT : ∀ v, diffs [h, u, v] P zeroVec = E zeroVec - E v := by
      intro v; show E zeroVec - E (xorVec zeroVec v) = _; rw [xorVec_zero_left]
    have hind : ∀ v, 2 * (if diffs [h, u, v] P zeroVec % 2 = 1 then (1 : Int) else 0) =
        1 - parSign (E zeroVec) * parSign (E v) := by
      intro v
      rw [hT, parSign_mul]
      unfold parSign
      by_cases h1 : (E zeroVec - E v) % 2 = 1
      · rw [if_pos h1, if_neg (by omega)]; rfl
      · rw [if_neg h1, if_pos (by omega)]; rfl
    rw [← sumVecs_mul_left, sumVecs_congr hind, sumVecs_sub, sumVecs_const, Int.mul_one,
      sumVecs_mul_left, affine_char_sum E hE]
    show _ = (2 : Int) ^ n - (2 : Int) ^ n * (if (∀ y, (E y - E zeroVec) % 2 = 0) then 1 else 0)
    by_cases hR : ∀ y, (E y - E zeroVec) % 2 = 0
    · rw [if_pos hR, if_pos hR]
      have e : parSign (E zeroVec) * ((2 : Int) ^ n * parSign (E zeroVec)) =
          (2 : Int) ^ n * (parSign (E zeroVec) * parSign (E zeroVec)) := by int_ring
      rw [e, parSign_sq]
    · rw [if_neg hR, if_neg hR, Int.mul_zero, Int.mul_zero]
  rw [← sumVecs_mul_left, sumVecs_congr hrow, sumVecs_sub, sumVecs_const, sumVecs_mul_left]
  int_ring

/-- Local autocorrelation of an active cube in direction `e₁`: `4 (-1)^{c₁}`. -/
theorem cube_autoc_tbl : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    ((if b0 then (1 : Int) else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
      (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
      (if b6 then 1 else 0) + (if b7 then 1 else 0)) % 2 = 1 →
    sumVecs (fun y => sign (tbl3 b0 b1 b2 b3 b4 b5 b6 b7 y) *
      sign (tbl3 b0 b1 b2 b3 b4 b5 b6 b7 (xorVec y (mk3 true false false)))) =
      4 * sign (cubePeak b0 b1 b2 b3 b4 b5 b6 b7 0) := by
  decide

theorem sign_decide_par (p : Int) : sign (decide (p % 2 = 1)) = parSign p := by
  by_cases h : p % 2 = 1
  · rw [decide_eq_true h]; unfold parSign; rw [if_neg (by omega)]; rfl
  · rw [decide_eq_false h]; unfold parSign; rw [if_pos (by omega)]; rfl

theorem comb3_xor_e1 {n : Nat} (e1 e2 e3 : Vec n) (y : Vec 3) :
    comb3 e1 e2 e3 (xorVec y (mk3 true false false)) = xorVec (comb3 e1 e2 e3 y) e1 := by
  funext i
  simp only [comb3, xorVec, mk3]
  generalize y 0 = a; generalize y 1 = b; generalize y 2 = c
  cases a <;> cases b <;> cases c <;> cases e1 i <;> cases e2 i <;> cases e3 i <;> rfl

/-- Summing the local autocorrelations over all base points gives `8 A(e₁)`. -/
theorem cube_autoc_sum {n : Nat} (P : Vec n → Int) (e1 e2 e3 : Vec n) :
    sumVecs (fun z => sumVecs (fun y => sign (locCube P e1 e2 e3 z y) *
      sign (locCube P e1 e2 e3 z (xorVec y (mk3 true false false))))) =
      8 * conv (fun x => parSign (P x)) e1 := by
  have e : ∀ z y, sign (locCube P e1 e2 e3 z y) *
      sign (locCube P e1 e2 e3 z (xorVec y (mk3 true false false))) =
      (fun x => parSign (P x) * parSign (P (xorVec x e1))) (xorVec z (comb3 e1 e2 e3 y)) := by
    intro z y
    show sign (decide (_ % 2 = 1)) * sign (decide (_ % 2 = 1)) = _
    rw [sign_decide_par, sign_decide_par, comb3_xor_e1, ← xorVec_assoc]
  rw [sumVecs_congr (fun z => sumVecs_congr (e z)), sumVecs_swap]
  rw [sumVecs_congr (fun y => sumVecs_xor_shift (comb3 e1 e2 e3 y)
    (fun x => parSign (P x) * parSign (P (xorVec x e1)))), sumVecs_const]
  rfl

/-- The local autocorrelation of the active cube at `z` is `4 (-1)^{c₁(z)}`. -/
theorem local_autoc_peak {n : Nat} (P : Vec n → Int) (hP : DegLe 3 P) (e1 e2 e3 : Vec n)
    (hact : diffs [e1, e2, e3] P zeroVec % 2 = 1) (z : Vec n) :
    sumVecs (fun y => sign (locCube P e1 e2 e3 z y) *
      sign (locCube P e1 e2 e3 z (xorVec y (mk3 true false false)))) =
      4 * sign (peakMap P e1 e2 e3 z 0) := by
  have hz : diffs [e1, e2, e3] P z % 2 = 1 := by
    have h4 := hP [e1, e2, e3, z] rfl zeroVec
    have e : diffs [e1, e2, e3, z] P zeroVec =
        diffs [e1, e2, e3] P zeroVec - diffs [e1, e2, e3] P (xorVec zeroVec z) := rfl
    rw [e, xorVec_zero_left] at h4; omega
  rw [diffs3_expand] at hz
  have q0 := cb_fff P e1 e2 e3 z
  have q1 := cb_tff P e1 e2 e3 z
  have q2 := cb_ftf P e1 e2 e3 z
  have q3 := cb_ttf P e1 e2 e3 z
  have q4 := cb_fft P e1 e2 e3 z
  have q5 := cb_tft P e1 e2 e3 z
  have q6 := cb_ftt P e1 e2 e3 z
  have q7 := cb_ttt P e1 e2 e3 z
  have hloc := locCube_tbl P e1 e2 e3 z
  show _ = 4 * sign (cubePeak (cb P e1 e2 e3 z false false false)
    (cb P e1 e2 e3 z true false false) (cb P e1 e2 e3 z false true false)
    (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z false false true)
    (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z false true true)
    (cb P e1 e2 e3 z true true true) 0)
  change locCube P e1 e2 e3 z = tbl3 (cb P e1 e2 e3 z false false false)
    (cb P e1 e2 e3 z true false false) (cb P e1 e2 e3 z false true false)
    (cb P e1 e2 e3 z true true false) (cb P e1 e2 e3 z false false true)
    (cb P e1 e2 e3 z true false true) (cb P e1 e2 e3 z false true true)
    (cb P e1 e2 e3 z true true true) at hloc
  rw [hloc]
  generalize cb P e1 e2 e3 z false false false = b0 at q0 ⊢
  generalize cb P e1 e2 e3 z true false false = b1 at q1 ⊢
  generalize cb P e1 e2 e3 z false true false = b2 at q2 ⊢
  generalize cb P e1 e2 e3 z true true false = b3 at q3 ⊢
  generalize cb P e1 e2 e3 z false false true = b4 at q4 ⊢
  generalize cb P e1 e2 e3 z true false true = b5 at q5 ⊢
  generalize cb P e1 e2 e3 z false true true = b6 at q6 ⊢
  generalize cb P e1 e2 e3 z true true true = b7 at q7 ⊢
  apply cube_autoc_tbl
  omega

/-- Number of base points `z` whose peak location is `y`. -/
def peakCount {n : Nat} (P : Vec n → Int) (e1 e2 e3 : Vec n) (y : Vec 3) : Int :=
  sumVecs (fun z => if isZeroVec (xorVec (peakMap P e1 e2 e3 z) y) then 1 else 0)

theorem sum_delta_at {n : Nat} (c : Vec n) (f : Vec n → Int) :
    sumVecs (fun y => if isZeroVec (xorVec c y) then f y else 0) = f c := by
  rw [← sumVecs_xor_shift c]
  have : ∀ y, (if isZeroVec (xorVec c (xorVec y c)) then f (xorVec y c) else 0) =
      (if isZeroVec y then f (xorVec y c) else 0) := by
    intro y
    rw [xorVec_comm y c, ← xorVec_assoc, xorVec_self, xorVec_zero_left]
  rw [sumVecs_congr this, sumVecs_delta_fun, xorVec_zero_left]

/-- A uniform peak-location map (every label hit `N/8` times) has zero first-coordinate
    character sum. -/
theorem uniform_char_zero {n : Nat} (P : Vec n → Int) (e1 e2 e3 : Vec n)
    (hu : ∀ y : Vec 3, 8 * peakCount P e1 e2 e3 y = (2 : Int) ^ n) :
    sumVecs (fun z => sign (peakMap P e1 e2 e3 z 0)) = 0 := by
  have e1' : ∀ z, sign (peakMap P e1 e2 e3 z 0) = sumVecs (fun y : Vec 3 =>
      if isZeroVec (xorVec (peakMap P e1 e2 e3 z) y) then sign (y 0) else 0) := by
    intro z; rw [sum_delta_at (peakMap P e1 e2 e3 z) (fun y => sign (y 0))]
  rw [sumVecs_congr e1', sumVecs_swap]
  have e2' : ∀ y : Vec 3, sumVecs (fun z =>
      if isZeroVec (xorVec (peakMap P e1 e2 e3 z) y) then sign (y 0) else 0) =
      sign (y 0) * peakCount P e1 e2 e3 y := by
    intro y; unfold peakCount; rw [← sumVecs_mul_left]; apply sumVecs_congr; intro z
    split <;> simp
  rw [sumVecs_congr e2']
  have h8 : 8 * sumVecs (fun y : Vec 3 => sign (y 0) * peakCount P e1 e2 e3 y) =
      sumVecs (fun y : Vec 3 => sign (y 0) * (2 : Int) ^ n) := by
    rw [← sumVecs_mul_left]; apply sumVecs_congr; intro y; rw [← hu y]; int_ring
  rw [sumVecs_mul_right] at h8
  have hs : sumVecs (fun y : Vec 3 => sign (y 0)) = 0 := by decide
  rw [hs, Int.zero_mul] at h8
  omega

open Classical in
/-- **Proposition 6.5 (propagation across active direction spaces).** Let `deg P ≤ 3` on an
    odd number `n` of variables obey the cubic minimal-cap directional bound
    `2|A(h)| < N` (`|R_P(h)| < 1/2`) for all `h ≠ 0`. Then there is a direction `h ≠ 0` such that
    * at least `15N²/32` ordered pairs `(u, v)` have `T(h, u, v) = 1`, so `span(h, u, v)` is an
      active three-space (each such space carries exactly 24 of these pairs, giving the
      monograph's `5N²/256` spaces), and
    * for every such pair the peak-location map of the active cube `(h, u, v)` is nonuniform:
      not every label in `F₂³` is hit exactly `N/8` times. -/
theorem active_space_propagation {n : Nat} (hn : n % 2 = 1) (P : Vec n → Int) (hP : DegLe 3 P)
    (hdir : ∀ h, h ≠ zeroVec →
      2 * iabs (conv (fun y => parSign (P y)) h) < (2 : Int) ^ n) :
    ∃ h, h ≠ zeroVec ∧
      15 * ((2 : Int) ^ n * (2 : Int) ^ n) ≤
        32 * sumVecs (fun u => sumVecs (fun v =>
          if diffs [h, u, v] P zeroVec % 2 = 1 then (1 : Int) else 0)) ∧
      ∀ u v, diffs [h, u, v] P zeroVec % 2 = 1 →
        ¬ ∀ y : Vec 3, 8 * peakCount P h u v y = (2 : Int) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  obtain ⟨h, hh0, hA⟩ := exists_autoc_ne_zero (fun y => parSign (P y)) (fun y => parSign_sq _)
  have hconv : conv (fun y => parSign (P y)) h = sumVecs (fun y => parSign (diff h P y)) := by
    unfold conv; apply sumVecs_congr; intro y; exact parSign_mul _ _
  refine ⟨h, hh0, ?_, ?_⟩
  · have hrad := radical_le_sixteenth hn (diff h P) (degLe_diff_of hP h) (by rw [← hconv]; exact hA)
      (by rw [← hconv]; exact hdir h hh0)
    have hcnt := active_pair_count P hP h
    generalize sumVecs (fun u => sumVecs (fun v =>
      if diffs [h, u, v] P zeroVec % 2 = 1 then (1 : Int) else 0)) = pairs at hcnt ⊢
    generalize sumVecs (fun u => if (∀ y, (diff u (diff h P) y - diff u (diff h P) zeroVec) % 2 = 0)
      then (1 : Int) else 0) = rad at hrad hcnt
    have hN := two_pow_pos (2 * m + 1)
    have a := Int.mul_le_mul_of_nonneg_left hrad (show 0 ≤ (2 : Int) ^ (2 * m + 1) by omega)
    have e1 : (2 : Int) ^ (2 * m + 1) * (16 * rad) = 16 * ((2 : Int) ^ (2 * m + 1) * rad) := by
      int_ring
    have e2 : (2 : Int) ^ (2 * m + 1) * ((2 : Int) ^ (2 * m + 1) - rad) =
        (2 : Int) ^ (2 * m + 1) * (2 : Int) ^ (2 * m + 1) - (2 : Int) ^ (2 * m + 1) * rad := by
      int_ring
    rw [e1] at a; rw [e2] at hcnt
    omega
  · intro u v hact huni
    have hz := uniform_char_zero P h u v huni
    have hs := cube_autoc_sum P h u v
    rw [sumVecs_congr (local_autoc_peak P hP h u v hact), sumVecs_mul_left, hz] at hs
    apply hA; omega

/-! ### 9.39 The quintic catalogue I: fast evaluation and the GL(5) action -/

/-- Canonical enumeration of `F₂ⁿ`, matching the recursion of `sumVecs`. -/
def enumVecs : (n : Nat) → List (Vec n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (enumVecs n).map (consVec false) ++ (enumVecs n).map (consVec true)

def lsum : List Int → Int
  | [] => 0
  | a :: l => a + lsum l

theorem lsum_append (l m : List Int) : lsum (l ++ m) = lsum l + lsum m := by
  induction l with
  | nil => simp [lsum]
  | cons a l ih => rw [List.cons_append, lsum, lsum, ih]; omega

theorem lsum_map_map {α β : Type} (f : β → Int) (g : α → β) (l : List α) :
    lsum ((l.map g).map f) = lsum (l.map (fun a => f (g a))) := by
  rw [List.map_map]; rfl

theorem sumVecs_enum : (n : Nat) → (f : Vec n → Int) → sumVecs f = lsum ((enumVecs n).map f)
  | 0, f => by simp [sumVecs, enumVecs, lsum]
  | n + 1, f => by
    rw [sumVecs, enumVecs, List.map_append, lsum_append, sumVecs_enum n, sumVecs_enum n,
      List.map_map, List.map_map]; rfl

/-- Fast Walsh spectrum, listed in the order of `enumVecs`. -/
def fwht : (n : Nat) → (Vec n → Int) → List Int
  | 0, g => [g (fun i => Fin.elim0 i)]
  | n + 1, g =>
    let A := fwht n (fun v => g (consVec false v))
    let B := fwht n (fun v => g (consVec true v))
    List.zipWith (· + ·) A B ++ List.zipWith (· - ·) A B

theorem zipWith_map_map {α : Type} (f : Int → Int → Int) (g h : α → Int) (l : List α) :
    List.zipWith f (l.map g) (l.map h) = l.map (fun a => f (g a) (h a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

theorem fwht_eq : (n : Nat) → (g : Vec n → Int) → fwht n g = (enumVecs n).map (walsh g)
  | 0, g => by
    simp only [fwht, enumVecs, List.map_cons, List.map_nil, walsh, sumVecs, dot, sign]
    show [g _] = [g _ * 1]; rw [Int.mul_one]
  | n + 1, g => by
    simp only [fwht]
    rw [fwht_eq n, fwht_eq n, zipWith_map_map, zipWith_map_map, enumVecs, List.map_append,
      List.map_map, List.map_map]
    congr 1
    · apply List.map_congr_left; intro a _
      show _ = walsh g (consVec false a)
      rw [walsh_cons]; show _ = _ + 1 * _; rw [Int.one_mul]
    · apply List.map_congr_left; intro a _
      show _ = walsh g (consVec true a)
      rw [walsh_cons]; show _ = _ + (-1) * _; omega

def cnt (v : Int) (L : List Int) : Int := lsum (L.map (fun w => if iabs w = v then 1 else 0))

theorem shapeCount_fast {k : Nat} (p : Vec k → Bool) (v : Int) :
    shapeCount p v = cnt v (fwht k (fun x => sign (p x))) := by
  unfold shapeCount cnt; rw [sumVecs_enum, fwht_eq, List.map_map]; rfl

/-! Kernel-friendly evaluation: force values to literals so that nothing is recomputed. -/

def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

def forceInt {α : Type} (a : Int) (k : Int → α) : α :=
  match a with
  | Int.ofNat n => forceNat n (fun m => k (Int.ofNat m))
  | Int.negSucc n => forceNat n (fun m => k (Int.negSucc m))

def forceI {α : Type} : List Int → (List Int → α) → α
  | [], k => k []
  | a :: l, k => forceInt a (fun a' => forceI l (fun r => k (a' :: r)))

def forceB {α : Type} : List Bool → (List Bool → α) → α
  | [], k => k []
  | true :: l, k => forceB l (fun r => k (true :: r))
  | false :: l, k => forceB l (fun r => k (false :: r))

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

theorem forceInt_eq {α : Type} (a : Int) (k : Int → α) : forceInt a k = k a := by
  cases a <;> simp only [forceInt, forceNat_eq]

theorem forceI_eq {α : Type} : (l : List Int) → (k : List Int → α) → forceI l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [forceI, forceInt_eq, forceI_eq l]

theorem forceB_eq {α : Type} : (l : List Bool) → (k : List Bool → α) → forceB l k = k l
  | [], _ => rfl
  | true :: l, k => by simp only [forceB, forceB_eq l]
  | false :: l, k => by simp only [forceB, forceB_eq l]

/-- Fast transform on a list of length `2^n`, forcing each half before combining. -/
def fwhtL : Nat → List Int → List Int
  | 0, L => L
  | n + 1, L =>
    forceI (fwhtL n (L.take (2 ^ n))) (fun A =>
      forceI (fwhtL n (L.drop (2 ^ n))) (fun B =>
        List.zipWith (· + ·) A B ++ List.zipWith (· - ·) A B))

theorem length_enumVecs : (n : Nat) → (enumVecs n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [enumVecs, List.length_append, List.length_map, List.length_map, length_enumVecs n,
      Nat.pow_succ]; omega

theorem fwhtL_eq : (n : Nat) → (g : Vec n → Int) → fwhtL n ((enumVecs n).map g) = fwht n g
  | 0, g => rfl
  | n + 1, g => by
    rw [fwhtL, forceI_eq, forceI_eq, fwht, enumVecs, List.map_append, List.map_map,
      List.map_map]
    have hl : ((enumVecs n).map (g ∘ consVec false)).length = 2 ^ n := by
      rw [List.length_map, length_enumVecs]
    rw [← hl, List.take_left, List.drop_left, fwhtL_eq n, fwhtL_eq n]
    rfl

/-- Shape computed from one forced fast transform. -/
def fastShape (p : Vec 5 → Bool) : List Int :=
  forceB ((enumVecs 5).map p) (fun t =>
    forceI (fwhtL 5 (t.map sign)) (fun L =>
      forceI [cnt 2 L, cnt 6 L, cnt 10 L, cnt 14 L, cnt 18 L, cnt 22 L, cnt 26 L, cnt 30 L]
        (fun S => S)))

theorem quinticShape_fast (p : Vec 5 → Bool) : quinticShape p = fastShape p := by
  unfold fastShape
  rw [forceB_eq, forceI_eq, forceI_eq, List.map_map]
  have : (sign ∘ p) = (fun x => sign (p x)) := rfl
  rw [this, fwhtL_eq]
  simp only [quinticShape, shapeCount_fast]

/-- Shape of a table (listed in `enumVecs` order). -/
def tableShape (t : List Bool) : List Int :=
  forceB t (fun t =>
    forceI (fwhtL 5 (t.map sign)) (fun L =>
      forceI [cnt 2 L, cnt 6 L, cnt 10 L, cnt 14 L, cnt 18 L, cnt 22 L, cnt 26 L, cnt 30 L]
        (fun S => S)))

def mk5 (a b c d e : Bool) : Vec 5 :=
  consVec a (consVec b (consVec c (consVec d (consVec e (fun i => Fin.elim0 i)))))

def enumB5 (F : Bool → Bool → Bool → Bool → Bool → Bool) : List Bool :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].flatMap fun c =>
    [false, true].flatMap fun d => [false, true].map fun e => F a b c d e

theorem enumVecs5_map (f : Vec 5 → Bool) :
    (enumVecs 5).map f = enumB5 (fun a b c d e => f (mk5 a b c d e)) := rfl

theorem quinticShape_table (p : Vec 5 → Bool) :
    quinticShape p = tableShape (enumB5 (fun a b c d e => p (mk5 a b c d e))) := by
  rw [quinticShape_fast, ← enumVecs5_map]; rfl

/-- The local normal form `x₁⋯x₅ + cubic + quadratic` with explicit coefficients. -/
def q5B (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : Bool)
    (a b c d e : Bool) : Bool :=
  xor (a && b && c && d && e) <|
  xor (xor (xor (xor (c0 && a && b && c) (c1 && a && b && d)) (xor (c2 && a && b && e) (c3 && a && c && d)))
    (xor (xor (c4 && a && c && e) (c5 && a && d && e)) (xor (c6 && b && c && d) (c7 && b && c && e))))
    (xor (xor (c8 && b && d && e) (c9 && c && d && e)) <|
  xor (xor (xor (q0 && a && b) (q1 && a && c)) (xor (q2 && a && d) (q3 && a && e)))
    (xor (xor (xor (q4 && b && c) (q5 && b && d)) (xor (q6 && b && e) (q7 && c && d))) (xor (q8 && c && e) (q9 && d && e))))


/-! ### Symmetry reduction for the quintic catalogue -/

theorem mk5_eta (x : Vec 5) : mk5 (x 0) (x 1) (x 2) (x 3) (x 4) = x := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl

theorem xorVec_eq_zero_iff {n : Nat} (u w : Vec n) : xorVec u w = zeroVec ↔ u = w := by
  constructor
  · intro h
    have : xorVec (xorVec u w) w = u := by rw [xorVec_assoc, xorVec_self, xorVec_zero_right]
    rw [h, xorVec_zero_left] at this; exact this.symm
  · intro h; rw [h, xorVec_self]

/-- Summation is invariant under an involution of the index set. -/
theorem sumVecs_invol {n : Nat} (g : Vec n → Vec n) (hg : ∀ x, g (g x) = x) (f : Vec n → Int) :
    sumVecs (fun x => f (g x)) = sumVecs f := by
  have e1 : ∀ x, f (g x) = sumVecs (fun y => if isZeroVec (xorVec (g x) y) then f y else 0) :=
    fun x => (sum_delta_at (g x) f).symm
  rw [sumVecs_congr e1, sumVecs_swap]
  apply sumVecs_congr; intro y
  have e2 : ∀ x, (if isZeroVec (xorVec (g x) y) then f y else 0) =
      (if isZeroVec (xorVec (g y) x) then (fun _ => f y) x else 0) := by
    intro x
    have : isZeroVec (xorVec (g x) y) = isZeroVec (xorVec (g y) x) := by
      apply Bool.eq_iff_iff.mpr
      rw [isZeroVec_true_iff, isZeroVec_true_iff, xorVec_eq_zero_iff, xorVec_eq_zero_iff]
      constructor
      · intro h; rw [← h, hg]
      · intro h; rw [← h, hg]
    rw [this]
  rw [sumVecs_congr e2, sum_delta_at]

/-- Walsh shape is invariant under an involutive affine change of variables `g` whose dual is the
    involution `h`: `j · g(y) = h(j) · y + β(j)`. -/
theorem shapeCount_invol {n : Nat} (p : Vec n → Bool) (g h : Vec n → Vec n) (β : Vec n → Bool)
    (hg : ∀ x, g (g x) = x) (hh : ∀ j, h (h j) = j)
    (hd : ∀ j y, dot j (g y) = xor (dot (h j) y) (β j)) (v : Int) :
    shapeCount (fun x => p (g x)) v = shapeCount p v := by
  have hw : ∀ j, walshBool (fun x => p (g x)) j = sign (β j) * walshBool p (h j) := by
    intro j
    show sumVecs (fun x => sign (p (g x)) * sign (dot j x)) = _
    have e : ∀ x, sign (p (g x)) * sign (dot j x) =
        (fun y => sign (p y) * sign (dot j (g y))) (g x) := by
      intro x; show _ = _ * sign (dot j (g (g x))); rw [hg]
    rw [sumVecs_congr e, sumVecs_invol g hg (fun y => sign (p y) * sign (dot j (g y)))]
    show _ = sign (β j) * sumVecs (fun y => sign (p y) * sign (dot (h j) y))
    rw [← sumVecs_mul_left]; apply sumVecs_congr; intro y
    rw [hd, sign_xor]; int_ring
  unfold shapeCount
  have e : ∀ j, (if iabs (walshBool (fun x => p (g x)) j) = v then (1 : Int) else 0) =
      (fun k => if iabs (walshBool p k) = v then (1 : Int) else 0) (h j) := by
    intro j
    rw [hw, iabs_signed]
    unfold sign; split <;> simp
  rw [sumVecs_congr e]
  exact sumVecs_invol h hh (fun k => if iabs (walshBool p k) = v then (1 : Int) else 0)

theorem quinticShape_invol (p : Vec 5 → Bool) (g h : Vec 5 → Vec 5) (β : Vec 5 → Bool)
    (hg : ∀ x, g (g x) = x) (hh : ∀ j, h (h j) = j)
    (hd : ∀ j y, dot j (g y) = xor (dot (h j) y) (β j)) :
    quinticShape (fun x => p (g x)) = quinticShape p := by
  simp only [quinticShape, shapeCount_invol p g h β hg hh hd]

structure C10 where
  (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool)
deriving DecidableEq

structure Q10 where
  (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 : Bool)
deriving DecidableEq

/-- `x₁⋯x₅ + cubic(C) + quadratic(Q)`. -/
def q5S (C : C10) (Q : Q10) (x : Vec 5) : Bool :=
  q5B C.c0 C.c1 C.c2 C.c3 C.c4 C.c5 C.c6 C.c7 C.c8 C.c9
    Q.q0 Q.q1 Q.q2 Q.q3 Q.q4 Q.q5 Q.q6 Q.q7 Q.q8 Q.q9 (x 0) (x 1) (x 2) (x 3) (x 4)

/-- Generators of the affine maps fixing the all-ones point: four transpositions and the
    transvection `x₀ ↦ x₀ + x₁ + 1`. All are involutions and fix `x₁⋯x₅`. -/
inductive Gen
  | sw01 | sw12 | sw23 | sw34 | tv

def gmap : Gen → Vec 5 → Vec 5
  | .sw01, x => mk5 (x 1) (x 0) (x 2) (x 3) (x 4)
  | .sw12, x => mk5 (x 0) (x 2) (x 1) (x 3) (x 4)
  | .sw23, x => mk5 (x 0) (x 1) (x 3) (x 2) (x 4)
  | .sw34, x => mk5 (x 0) (x 1) (x 2) (x 4) (x 3)
  | .tv, x => mk5 (xor (xor (x 0) (x 1)) true) (x 1) (x 2) (x 3) (x 4)

def hmap : Gen → Vec 5 → Vec 5
  | .tv, j => mk5 (j 0) (xor (j 0) (j 1)) (j 2) (j 3) (j 4)
  | g, j => gmap g j

def bmap : Gen → Vec 5 → Bool
  | .tv, j => j 0
  | _, _ => false

theorem gmap_invol (g : Gen) (x : Vec 5) : gmap g (gmap g x) = x := by
  conv => rhs; rw [← mk5_eta x]
  cases g
  · rfl
  · rfl
  · rfl
  · rfl
  · show mk5 (xor (xor (xor (xor (x 0) (x 1)) true) (x 1)) true) (x 1) (x 2) (x 3) (x 4) = _
    cases x 0 <;> cases x 1 <;> rfl

theorem hmap_invol (g : Gen) (j : Vec 5) : hmap g (hmap g j) = j := by
  cases g
  · exact gmap_invol .sw01 j
  · exact gmap_invol .sw12 j
  · exact gmap_invol .sw23 j
  · exact gmap_invol .sw34 j
  · conv => rhs; rw [← mk5_eta j]
    show mk5 (j 0) (xor (j 0) (xor (j 0) (j 1))) (j 2) (j 3) (j 4) = _
    cases j 0 <;> cases j 1 <;> rfl

theorem dot_mk5 (a b c d e a' b' c' d' e' : Bool) :
    dot (mk5 a b c d e) (mk5 a' b' c' d' e') =
      xor (a && a') (xor (b && b') (xor (c && c') (xor (d && d') (xor (e && e') false)))) := rfl

theorem gmap_dual (g : Gen) (j y : Vec 5) :
    dot j (gmap g y) = xor (dot (hmap g j) y) (bmap g j) := by
  rw [← mk5_eta j, ← mk5_eta y]
  generalize j 0 = a; generalize j 1 = b; generalize j 2 = c; generalize j 3 = d
  generalize j 4 = e; generalize y 0 = a'; generalize y 1 = b'; generalize y 2 = c'
  generalize y 3 = d'; generalize y 4 = e'
  cases g <;> simp only [gmap, hmap, bmap, dot_mk5] <;>
    cases a <;> cases b <;> cases a' <;> cases b' <;> cases c <;> cases c' <;> cases d <;>
    cases d' <;> cases e <;> cases e' <;> rfl

theorem quinticShape_gen (g : Gen) (p : Vec 5 → Bool) :
    quinticShape (fun x => p (gmap g x)) = quinticShape p :=
  quinticShape_invol p (gmap g) (hmap g) (bmap g) (gmap_invol g) (hmap_invol g) (gmap_dual g)

def actC_sw01 (C : C10) : C10 := ⟨C.c0, C.c1, C.c2, C.c6, C.c7, C.c8, C.c3, C.c4, C.c5, C.c9⟩
def actQ_sw01 (C : C10) (Q : Q10) : Q10 := ⟨Q.q0, Q.q4, Q.q5, Q.q6, Q.q1, Q.q2, Q.q3, Q.q7, Q.q8, Q.q9⟩
def lin_sw01 (C : C10) (Q : Q10) : Vec 5 := mk5 (false) (false) (false) (false) (false)
def cst_sw01 (C : C10) (Q : Q10) : Bool := false

def actC_sw12 (C : C10) : C10 := ⟨C.c0, C.c3, C.c4, C.c1, C.c2, C.c5, C.c6, C.c7, C.c9, C.c8⟩
def actQ_sw12 (C : C10) (Q : Q10) : Q10 := ⟨Q.q1, Q.q0, Q.q2, Q.q3, Q.q4, Q.q7, Q.q8, Q.q5, Q.q6, Q.q9⟩
def lin_sw12 (C : C10) (Q : Q10) : Vec 5 := mk5 (false) (false) (false) (false) (false)
def cst_sw12 (C : C10) (Q : Q10) : Bool := false

def actC_sw23 (C : C10) : C10 := ⟨C.c1, C.c0, C.c2, C.c3, C.c5, C.c4, C.c6, C.c8, C.c7, C.c9⟩
def actQ_sw23 (C : C10) (Q : Q10) : Q10 := ⟨Q.q0, Q.q2, Q.q1, Q.q3, Q.q5, Q.q4, Q.q6, Q.q7, Q.q9, Q.q8⟩
def lin_sw23 (C : C10) (Q : Q10) : Vec 5 := mk5 (false) (false) (false) (false) (false)
def cst_sw23 (C : C10) (Q : Q10) : Bool := false

def actC_sw34 (C : C10) : C10 := ⟨C.c0, C.c2, C.c1, C.c4, C.c3, C.c5, C.c7, C.c6, C.c8, C.c9⟩
def actQ_sw34 (C : C10) (Q : Q10) : Q10 := ⟨Q.q0, Q.q1, Q.q3, Q.q2, Q.q4, Q.q6, Q.q5, Q.q8, Q.q7, Q.q9⟩
def lin_sw34 (C : C10) (Q : Q10) : Vec 5 := mk5 (false) (false) (false) (false) (false)
def cst_sw34 (C : C10) (Q : Q10) : Bool := false

def actC_tv (C : C10) : C10 := ⟨C.c0, C.c1, C.c2, C.c3, C.c4, C.c5, (xor C.c3 C.c6), (xor C.c4 C.c7), (xor C.c5 C.c8), C.c9⟩
def actQ_tv (C : C10) (Q : Q10) : Q10 := ⟨Q.q0, Q.q1, Q.q2, Q.q3, (xor Q.q1 Q.q4), (xor Q.q2 Q.q5), (xor Q.q3 Q.q6), (xor C.c3 Q.q7), (xor C.c4 Q.q8), (xor C.c5 Q.q9)⟩
def lin_tv (C : C10) (Q : Q10) : Vec 5 := mk5 (false) (false) (Q.q1) (Q.q2) (Q.q3)
def cst_tv (C : C10) (Q : Q10) : Bool := false

def actC : Gen → C10 → C10
  | .sw01 => actC_sw01 | .sw12 => actC_sw12 | .sw23 => actC_sw23 | .sw34 => actC_sw34
  | .tv => actC_tv

def actQ : Gen → C10 → Q10 → Q10
  | .sw01 => actQ_sw01 | .sw12 => actQ_sw12 | .sw23 => actQ_sw23 | .sw34 => actQ_sw34
  | .tv => actQ_tv

def linG : Gen → C10 → Q10 → Vec 5
  | .sw01 => lin_sw01 | .sw12 => lin_sw12 | .sw23 => lin_sw23 | .sw34 => lin_sw34
  | .tv => lin_tv

def cstG : Gen → C10 → Q10 → Bool
  | .sw01 => cst_sw01 | .sw12 => cst_sw12 | .sw23 => cst_sw23 | .sw34 => cst_sw34
  | .tv => cst_tv

def ind (b : Bool) : Int := if b then 1 else 0

theorem ind_xor (a b : Bool) : ind (xor a b) = (ind a + ind b) % 2 := by
  cases a <;> cases b <;> rfl

theorem ind_true : ind true = 1 := rfl

theorem ind_false : ind false = 0 := rfl

theorem eq_of_ind (a b : Bool) (h : ind a % 2 = ind b % 2) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

theorem xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by cases a <;> cases b <;> rfl

theorem q5B_sw01_false (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (b) (false) (c) (d) (e) =
      xor (xor (q5B (c0) (c1) (c2) (c6) (c7) (c8) (c3) (c4) (c5) (c9) (q0) (q4) (q5) (q6) (q1) (q2) (q3) (q7) (q8) (q9) false b c d e) (xor (false && false) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_sw01_true (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (b) (true) (c) (d) (e) =
      xor (xor (q5B (c0) (c1) (c2) (c6) (c7) (c8) (c3) (c4) (c5) (c9) (q0) (q4) (q5) (q6) (q1) (q2) (q3) (q7) (q8) (q9) true b c d e) (xor (false && true) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_sw12_false (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (false) (c) (b) (d) (e) =
      xor (xor (q5B (c0) (c3) (c4) (c1) (c2) (c5) (c6) (c7) (c9) (c8) (q1) (q0) (q2) (q3) (q4) (q7) (q8) (q5) (q6) (q9) false b c d e) (xor (false && false) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_sw12_true (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (true) (c) (b) (d) (e) =
      xor (xor (q5B (c0) (c3) (c4) (c1) (c2) (c5) (c6) (c7) (c9) (c8) (q1) (q0) (q2) (q3) (q4) (q7) (q8) (q5) (q6) (q9) true b c d e) (xor (false && true) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_sw23_false (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (false) (b) (d) (c) (e) =
      xor (xor (q5B (c1) (c0) (c2) (c3) (c5) (c4) (c6) (c8) (c7) (c9) (q0) (q2) (q1) (q3) (q5) (q4) (q6) (q7) (q9) (q8) false b c d e) (xor (false && false) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_sw23_true (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (true) (b) (d) (c) (e) =
      xor (xor (q5B (c1) (c0) (c2) (c3) (c5) (c4) (c6) (c8) (c7) (c9) (q0) (q2) (q1) (q3) (q5) (q4) (q6) (q7) (q9) (q8) true b c d e) (xor (false && true) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_sw34_false (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (false) (b) (c) (e) (d) =
      xor (xor (q5B (c0) (c2) (c1) (c4) (c3) (c5) (c7) (c6) (c8) (c9) (q0) (q1) (q3) (q2) (q4) (q6) (q5) (q8) (q7) (q9) false b c d e) (xor (false && false) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_sw34_true (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 (true) (b) (c) (e) (d) =
      xor (xor (q5B (c0) (c2) (c1) (c4) (c3) (c5) (c7) (c6) (c8) (c9) (q0) (q1) (q3) (q2) (q4) (q6) (q5) (q8) (q7) (q9) true b c d e) (xor (false && true) (xor (false && b) (xor (false && c) (xor (false && d) (xor (false && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_tv_false (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 ((xor (xor false b) true)) (b) (c) (d) (e) =
      xor (xor (q5B (c0) (c1) (c2) (c3) (c4) (c5) ((xor c3 c6)) ((xor c4 c7)) ((xor c5 c8)) (c9) (q0) (q1) (q2) (q3) ((xor q1 q4)) ((xor q2 q5)) ((xor q3 q6)) ((xor c3 q7)) ((xor c4 q8)) ((xor c5 q9)) false b c d e) (xor (false && false) (xor (false && b) (xor (q1 && c) (xor (q2 && d) (xor (q3 && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem q5B_tv_true (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e : Bool) :
    q5B c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 ((xor (xor true b) true)) (b) (c) (d) (e) =
      xor (xor (q5B (c0) (c1) (c2) (c3) (c4) (c5) ((xor c3 c6)) ((xor c4 c7)) ((xor c5 c8)) (c9) (q0) (q1) (q2) (q3) ((xor q1 q4)) ((xor q2 q5)) ((xor q3 q6)) ((xor c3 q7)) ((xor c4 q8)) ((xor c5 q9)) true b c d e) (xor (false && true) (xor (false && b) (xor (q1 && c) (xor (q2 && d) (xor (q3 && e) false)))))) false := by
  cases b <;> cases c <;> cases d <;> cases e <;>
  (apply eq_of_ind
   simp only [q5B, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.xor_false,
    Bool.false_xor, Bool.xor_self, ind_xor, ind_true, ind_false, Int.emod_add_emod, Int.add_emod_emod, Int.emod_emod_of_dvd]
     <;> omega)

theorem gen_poly5 (g : Gen) (C : C10) (Q : Q10) (a b c d e : Bool) :
    q5S C Q (gmap g (mk5 a b c d e)) =
      xor (xor (q5S (actC g C) (actQ g C Q) (mk5 a b c d e))
        (dot (linG g C Q) (mk5 a b c d e))) (cstG g C Q) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := C
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := Q
  cases g <;> cases a
  · exact q5B_sw01_false c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_sw01_true c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_sw12_false c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_sw12_true c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_sw23_false c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_sw23_true c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_sw34_false c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_sw34_true c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_tv_false c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e
  · exact q5B_tv_true c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 b c d e

/-! ### 9.40 The quintic catalogue II: orbit certificate -/

theorem q5S_gen (g : Gen) (C : C10) (Q : Q10) (x : Vec 5) :
    q5S C Q (gmap g x) = xor (xor (q5S (actC g C) (actQ g C Q) x) (dot (linG g C Q) x))
      (cstG g C Q) := by
  have := gen_poly5 g C Q (x 0) (x 1) (x 2) (x 3) (x 4)
  rw [mk5_eta] at this; exact this

theorem quinticShape_step (g : Gen) (C : C10) (Q : Q10) :
    quinticShape (q5S C Q) = quinticShape (q5S (actC g C) (actQ g C Q)) := by
  rw [← quinticShape_gen g (q5S C Q)]
  have : (fun x => q5S C Q (gmap g x)) =
      affineMove (q5S (actC g C) (actQ g C Q)) zeroVec (linG g C Q) (cstG g C Q) := by
    funext x; rw [q5S_gen]; unfold affineMove; rw [xorVec_zero_right]
  rw [this]; simp only [quinticShape, shapeCount_affineMove]

def applyW : List Gen → C10 → Q10 → C10 × Q10
  | [], C, Q => (C, Q)
  | g :: w, C, Q => applyW w (actC g C) (actQ g C Q)

def applyWC : List Gen → C10 → C10
  | [], C => C
  | g :: w, C => applyWC w (actC g C)

theorem applyW_fst : (w : List Gen) → (C : C10) → (Q : Q10) → (applyW w C Q).1 = applyWC w C
  | [], _, _ => rfl
  | _ :: w, _, _ => applyW_fst w _ _

theorem quinticShape_word : (w : List Gen) → (C : C10) → (Q : Q10) →
    quinticShape (q5S C Q) = quinticShape (q5S (applyW w C Q).1 (applyW w C Q).2)
  | [], _, _ => rfl
  | g :: w, C, Q => by rw [quinticShape_step g C Q]; exact quinticShape_word w _ _

/-- Representatives of the three cubic classes: `0`, `x₀x₁x₂`, `x₀x₁x₄ + x₀x₂x₃`. -/
def rC0 : C10 := ⟨false, false, false, false, false, false, false, false, false, false⟩
def rC2 : C10 := ⟨true, false, false, false, false, false, false, false, false, false⟩
def rC4 : C10 := ⟨false, false, true, true, false, false, false, false, false, false⟩

/-- Certificate: a word in the generators taking each cubic part to its representative
    (found by breadth-first search). -/
def cert (C : C10) : List Gen :=
  (bif C.c0 then (bif C.c1 then (bif C.c2 then (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]))))))) else (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])))))))) else (bif C.c2 then (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))))))) else (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw12])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw23, Gen.sw34, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw34, Gen.sw01] else []))))))))) else (bif C.c1 then (bif C.c2 then (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))))))) else (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw34, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw23])))))))) else (bif C.c2 then (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.tv]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12] else [Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23]))))))) else (bif C.c3 then (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23])))))) else (bif C.c4 then (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw12]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw01, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw23, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw34, Gen.sw12, Gen.sw23]))))) else (bif C.c5 then (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12] else [Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw23, Gen.sw12, Gen.sw01]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01] else [Gen.sw34, Gen.sw23, Gen.sw12, Gen.sw01])) else (bif C.c8 then (bif C.c9 then [Gen.tv, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])))) else (bif C.c6 then (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw34, Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw34, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw01, Gen.sw12, Gen.sw23]))) else (bif C.c7 then (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw12, Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw23, Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw34, Gen.sw01, Gen.sw12, Gen.sw23])) else (bif C.c8 then (bif C.c9 then [Gen.sw01, Gen.sw12, Gen.tv, Gen.sw23, Gen.sw34, Gen.sw12, Gen.sw23] else [Gen.sw23, Gen.sw34, Gen.sw01, Gen.sw12, Gen.sw23]) else (bif C.c9 then [Gen.sw12, Gen.sw23, Gen.sw34, Gen.sw01, Gen.sw12, Gen.sw23] else []))))))))))

theorem cert_ok : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Bool,
    applyWC (cert ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩) ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ = rC0 ∨
    applyWC (cert ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩) ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ = rC2 ∨
    applyWC (cert ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩) ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ = rC4 := by
  decide +kernel

/-! ### Enumeration membership -/

theorem mem_enumVecs : (n : Nat) → (v : Vec n) → v ∈ enumVecs n
  | 0, v => by
    have : v = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    subst this; simp [enumVecs]
  | n + 1, v => by
    rw [← consVec_eta v, enumVecs, List.mem_append]
    generalize v ⟨0, Nat.zero_lt_succ n⟩ = b
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨_, mem_enumVecs n _, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨_, mem_enumVecs n _, rfl⟩)

theorem forall_enum {n : Nat} (q : Vec n → Bool) (h : (enumVecs n).all q = true) :
    ∀ v, q v = true := by
  intro v; rw [List.all_eq_true] at h; exact h v (mem_enumVecs n v)

/-! ### Counting form of the catalogue: histograms and sums over the quadratic part -/

def forceLL {α : Type} : List (List Int) → (List (List Int) → α) → α
  | [], k => k []
  | a :: l, k => forceI a (fun a' => forceLL l (fun r => k (a' :: r)))

theorem forceLL_eq {α : Type} : (l : List (List Int)) → (k : List (List Int) → α) →
    forceLL l k = k l
  | [], _ => rfl
  | a :: l, k => by simp only [forceLL, forceI_eq, forceLL_eq l]

/-- Number of entries of `L` equal to `row`. -/
def bcount (row : List Int) (L : List (List Int)) : Int :=
  lsum (L.map (fun s => if s = row then 1 else 0))

/-- Histogram of `L` over the sixteen table rows. -/
def hist (L : List (List Int)) : List Int := quinticTable.map (fun row => bcount row L)

/-- Shape of `x₁⋯x₅ + C + Q` from the last six bits of `Q` as a list. -/
def shapeOf6 (C : C10) (q0 q1 q2 q3 : Bool) : List Bool → List Int
  | [a, b, c, d, e, f] => tableShape (enumB5 (q5B C.c0 C.c1 C.c2 C.c3 C.c4 C.c5 C.c6 C.c7
    C.c8 C.c9 q0 q1 q2 q3 a b c d e f))
  | _ => []

/-- Shapes of the 64 completions `x₁⋯x₅ + C + Q` with `Q`'s first four bits fixed (the other
    six bits are forced to literals before the transform). -/
def chunkShapes (C : C10) (q0 q1 q2 q3 : Bool) : List (List Int) :=
  (enumVecs 6).map (fun v => forceB [v 0, v 1, v 2, v 3, v 4, v 5] (shapeOf6 C q0 q1 q2 q3))

/-- One kernel pass over a chunk: every shape lies in `sub`, and the histogram is `h`. -/
def chunkOK (C : C10) (q0 q1 q2 q3 : Bool) (sub : List (List Int)) (h : List Int) : Bool :=
  forceLL (chunkShapes C q0 q1 q2 q3)
    (fun L => L.all (fun s => decide (s ∈ sub)) && decide (hist L = h))

def mk6 (a b c d e f : Bool) : Vec 6 :=
  consVec a (consVec b (consVec c (consVec d (consVec e (consVec f (fun i => Fin.elim0 i))))))

def toQ (v : Vec 10) : Q10 := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9⟩

def ofQ (Q : Q10) : Vec 10 := fun i =>
  if i.val = 0 then Q.q0 else if i.val = 1 then Q.q1 else if i.val = 2 then Q.q2 else
  if i.val = 3 then Q.q3 else if i.val = 4 then Q.q4 else if i.val = 5 then Q.q5 else
  if i.val = 6 then Q.q6 else if i.val = 7 then Q.q7 else if i.val = 8 then Q.q8 else Q.q9

theorem toQ_ofQ (Q : Q10) : toQ (ofQ Q) = Q := by cases Q; rfl

theorem ofQ_toQ (v : Vec 10) : ofQ (toQ v) = v := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl | ⟨8, _⟩ => rfl | ⟨9, _⟩ => rfl
  | ⟨k + 10, h⟩ => exact absurd h (by omega)

/-- Sum over the `2¹⁰` quadratic parts. -/
def sumQ (f : Q10 → Int) : Int := sumVecs (fun v : Vec 10 => f (toQ v))

theorem sumQ_invol (σ : Q10 → Q10) (hσ : ∀ Q, σ (σ Q) = Q) (f : Q10 → Int) :
    sumQ (fun Q => f (σ Q)) = sumQ f := by
  unfold sumQ
  have h := sumVecs_invol (fun v => ofQ (σ (toQ v)))
    (fun v => by simp only [toQ_ofQ, hσ, ofQ_toQ]) (fun v => f (toQ v))
  simp only [toQ_ofQ] at h
  exact h

theorem actQ_invol (g : Gen) (C : C10) (Q : Q10) : actQ g C (actQ g C Q) = Q := by
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := Q
  cases g <;> simp only [actQ, actQ_sw01, actQ_sw12, actQ_sw23, actQ_sw34, actQ_tv,
    xor_cancel_left]

/-- Shape statistics are the same for `C` and for any word image of `C`. -/
theorem sumQ_word (F : List Int → Int) : (w : List Gen) → (C : C10) →
    sumQ (fun Q => F (quinticShape (q5S C Q))) =
      sumQ (fun Q => F (quinticShape (q5S (applyWC w C) Q)))
  | [], _ => rfl
  | g :: w, C => by
    have e : ∀ Q, F (quinticShape (q5S C Q)) = F (quinticShape (q5S (actC g C) (actQ g C Q))) :=
      fun Q => by rw [quinticShape_step g C Q]
    have h1 : sumQ (fun Q => F (quinticShape (q5S C Q))) =
        sumQ (fun Q => F (quinticShape (q5S (actC g C) (actQ g C Q)))) := by
      unfold sumQ; exact sumVecs_congr (fun v => e (toQ v))
    have h2 := sumQ_invol (actQ g C) (actQ_invol g C)
      (fun Q => F (quinticShape (q5S (actC g C) Q)))
    have h3 := sumQ_word F w (actC g C)
    rw [h1, h2, h3]; rfl

/-- Sum over four Boolean prefix bits. -/
def sum4 (g : Bool → Bool → Bool → Bool → Int) : Int :=
  sumVecs (fun u : Vec 4 => g (u 0) (u 1) (u 2) (u 3))

theorem sumQ_split (f : Q10 → Int) :
    sumQ f = sum4 (fun b0 b1 b2 b3 => sumVecs (fun v : Vec 6 =>
      f ⟨b0, b1, b2, b3, v 0, v 1, v 2, v 3, v 4, v 5⟩)) := rfl

theorem quinticShape_q5S (C : C10) (Q : Q10) :
    quinticShape (q5S C Q) = tableShape (enumB5 (q5B C.c0 C.c1 C.c2 C.c3 C.c4 C.c5 C.c6 C.c7
      C.c8 C.c9 Q.q0 Q.q1 Q.q2 Q.q3 Q.q4 Q.q5 Q.q6 Q.q7 Q.q8 Q.q9)) := by
  rw [quinticShape_table]; rfl

theorem getD_map_table (f : List Int → Int) (i : Nat) (hi : i < 16) :
    (quinticTable.map f).getD i 0 = f (quinticTable.getD i []) := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
    i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- **Chunk facts to class facts.** If every chunk of the class of `C` passes, all shapes lie in
    `sub` and the row counts are the sums of the chunk histograms. -/
theorem rep_facts (C : C10) (sub : List (List Int)) (H : Bool → Bool → Bool → Bool → List Int)
    (hk : ∀ b0 b1 b2 b3, chunkOK C b0 b1 b2 b3 sub (H b0 b1 b2 b3) = true) :
    (∀ Q, quinticShape (q5S C Q) ∈ sub) ∧
    ∀ i, i < 16 → sumQ (fun Q => if quinticShape (q5S C Q) = quinticTable.getD i [] then 1 else 0) =
      sum4 (fun b0 b1 b2 b3 => (H b0 b1 b2 b3).getD i 0) := by
  have hk' : ∀ b0 b1 b2 b3, (chunkShapes C b0 b1 b2 b3).all (fun s => decide (s ∈ sub)) = true ∧
      hist (chunkShapes C b0 b1 b2 b3) = H b0 b1 b2 b3 := by
    intro b0 b1 b2 b3
    have := hk b0 b1 b2 b3
    unfold chunkOK at this
    rw [forceLL_eq, Bool.and_eq_true, decide_eq_true_iff] at this
    exact this
  constructor
  · intro Q
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := Q
    have h := (hk' q0 q1 q2 q3).1
    rw [List.all_eq_true] at h
    have hm := h _ (List.mem_map_of_mem _ (mem_enumVecs 6 (mk6 q4 q5 q6 q7 q8 q9)))
    rw [forceB_eq] at hm
    rw [quinticShape_q5S]
    exact of_decide_eq_true hm
  · intro i hi
    rw [sumQ_split]
    unfold sum4
    apply sumVecs_congr; intro u
    dsimp only
    rw [← (hk' (u 0) (u 1) (u 2) (u 3)).2, hist, getD_map_table _ i hi, bcount, chunkShapes,
      List.map_map, ← sumVecs_enum]
    apply sumVecs_congr; intro v
    rw [quinticShape_q5S]
    simp only [Function.comp, forceB_eq]
    rfl

end SpectralArithmeticRigidity
