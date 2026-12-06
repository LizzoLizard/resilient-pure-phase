/-
  ChallengeDefs.lean: the definitions used in the statements of `Challenge.lean`.

  No imports (Lean core only). This file and `Challenge.lean` are the trusted part:
  a reader only needs to check that these definitions mean what they say.
-/

namespace ResilientChallenge

/-- Boolean vectors `F_2^n`, as functions `Fin n → Bool`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- Sign encoding: `false ↦ +1`, `true ↦ -1`. -/
def sign (b : Bool) : Int := if b then -1 else 1

/-- Prepend a coordinate. -/
def consVec {n : Nat} (b : Bool) (v : Vec n) : Vec (n + 1) :=
  fun i => match i with
    | ⟨0, _⟩ => b
    | ⟨k + 1, h⟩ => v ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Drop the first coordinate. -/
def tailVec {n : Nat} (v : Vec (n + 1)) : Vec n :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Sum of an integer-valued function over all `2^n` vectors of `F_2^n`. -/
def sumVecs : {n : Nat} → (Vec n → Int) → Int
  | 0, g => g (fun i => Fin.elim0 i)
  | _ + 1, g =>
    sumVecs (fun v => g (consVec false v)) +
    sumVecs (fun v => g (consVec true v))

/-- Inner product `a · x` modulo 2. -/
def dot : {n : Nat} → Vec n → Vec n → Bool
  | 0, _, _ => false
  | _ + 1, a, x =>
    xor (a ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩)
        (dot (tailVec a) (tailVec x))

/-- Hamming weight of a vector: the number of coordinates equal to `true`. -/
def wt : {n : Nat} → Vec n → Nat
  | 0, _ => 0
  | _ + 1, a => (if a ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + wt (tailVec a)

/-- Hamming distance `|{x : F(x) ≠ G(x)}|`. -/
def hammingDist {n : Nat} (F G : Vec n → Bool) : Int :=
  sumVecs (fun x => if F x != G x then 1 else 0)

/-- The affine function `x ↦ (a · x) ⊕ c`. -/
def affine {n : Nat} (a : Vec n) (c : Bool) (x : Vec n) : Bool :=
  xor (dot a x) c

/-- `nl(F) ≥ d`: `F` is at Hamming distance at least `d` from every affine function. -/
def hasNonlinearityAtLeast (n : Nat) (F : Vec n → Bool) (d : Int) : Prop :=
  ∀ (a : Vec n) (c : Bool), d ≤ hammingDist F (affine a c)

/-- Walsh–Hadamard transform `W_g(a) = ∑_x g(x) (-1)^(a · x)`. -/
def walsh {n : Nat} (g : Vec n → Int) (a : Vec n) : Int :=
  sumVecs (fun x => g x * sign (dot a x))

/-- Walsh–Hadamard transform of a Boolean function: `W_F(a) = ∑_x (-1)^(F(x) + a · x)`. -/
def walshBool {n : Nat} (F : Vec n → Bool) (a : Vec n) : Int :=
  walsh (fun x => sign (F x)) a

/-- `F` is `t`-resilient: `W_F(a) = 0` whenever `wt(a) ≤ t` (balanced and `t`-th order
    correlation immune). -/
def IsResilient {n : Nat} (t : Nat) (F : Vec n → Bool) : Prop :=
  ∀ a : Vec n, wt a ≤ t → walshBool F a = 0

/-- `F` is `t`-th order correlation immune (not necessarily balanced): `W_F(a) = 0` whenever
    `1 ≤ wt(a) ≤ t`. -/
def IsCorrImmune {n : Nat} (t : Nat) (F : Vec n → Bool) : Prop :=
  ∀ a : Vec n, 1 ≤ wt a → wt a ≤ t → walshBool F a = 0

end ResilientChallenge
