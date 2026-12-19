/-
  CoclassResolution.lean
  Pure Init-only Lean 4.36.0 formalization of core algebraic identities,
  combinatorial bounds, congruence certificates, anisotropy witnesses,
  and invariant lemmas supporting the complete resolution of
  Distler-Eick Conjecture I (J. Algebra 373, 2013, 491-501).

  Author: Lluis Eriksson
  Policy: Init-only (zero Mathlib), zero sorry/admit/native_decide,
          axioms subset of {propext, Quot.sound}.
-/

namespace CoclassResolution

/-! ## 1. Uniform upper bound arithmetic (Theorem 2) -/

def uniformBound (r : Nat) : Nat := (r + 1) ^ (r * r + 3 * r)

theorem uniform_bound_r0 : uniformBound 0 = 1 := rfl
theorem uniform_bound_r1 : uniformBound 1 = 16 := rfl
theorem uniform_bound_r2 : uniformBound 2 = 59049 := rfl
theorem uniform_bound_r3 : uniformBound 3 = 68719476736 := rfl

theorem uniform_bound_pos (r : Nat) : 0 < uniformBound r := by
  unfold uniformBound
  exact Nat.pow_pos (Nat.succ_pos r)

/-! ## 2. Coclass and quotient threshold arithmetic (Theorems 1, 4, 5) -/

theorem coclass_zero_union (j m r : Nat) (hm : m + 1 ≤ r) :
    ((j - 1) + (m + 1) + (r - (m + 1))) - (j - 1) = r := by
  omega

theorem quotient_square_vanishes_threshold (j : Nat) (hj : 4 ≤ j) :
    j ≤ 2 * (j - 2) := by
  omega

theorem quotient_square_fails_at_j3 : ¬ (3 ≤ 2 * (3 - 2)) := by
  omega

/-! ## 3. Abstract commutative ring / field normalization for coclass r = 2 (Theorem 4) -/

structure FieldOps (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv : ∀ x, x ≠ zero → mul x (inv x) = one

section FieldLemmas
variable {K : Type} (F : FieldOps K)

theorem right_distrib (x y z : K) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

theorem add_zero (x : K) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (x : K) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

theorem mul_zero (x : K) : F.mul x F.zero = F.zero := by
  have h1 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.mul x F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun t => F.add t (F.neg (F.mul x F.zero))) h1
  rw [F.add_assoc, F.add_neg, add_zero] at h2
  exact h2

theorem mul_neg (x y : K) : F.mul x (F.neg y) = F.neg (F.mul x y) := by
  have h1 : F.add (F.mul x y) (F.mul x (F.neg y)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, mul_zero]
  have h2 := congrArg (fun t => F.add (F.neg (F.mul x y)) t) h1
  rw [← F.add_assoc, F.add_comm (F.neg (F.mul x y)) (F.mul x y), F.add_neg, F.zero_add, add_zero] at h2
  exact h2

theorem neg_mul (x y : K) : F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem inv_mul (x : K) (hx : x ≠ F.zero) : F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv x hx]

/-- Coclass-2 commutative normalization (Theorem 4, Subcase 2a):
    For any a, c in K with c != 0, choosing alpha = 1, beta = -a * c^{-1},
    delta = 1, lam = c maps (a, a, c) to (0, 0, 1). -/
theorem coclass2_comm_normalize (a c : K) (hc : c ≠ F.zero) :
    let beta := F.neg (F.mul a (F.inv c))
    let a' := F.mul (F.add (F.mul F.one a) (F.mul beta c)) (F.inv c)
    let c' := F.mul c (F.inv c)
    a' = F.zero ∧ c' = F.one := by
  dsimp only
  constructor
  · rw [F.one_mul, neg_mul, F.mul_assoc, inv_mul F c hc, mul_one, F.add_neg, F.mul_comm, mul_zero]
  · exact F.mul_inv c hc

/-- Coclass-2 non-commutative normalization (Theorem 4, Subcase 2b):
    For any a, b, c in K with c != 0 and d := b - a != 0, choosing
    alpha = c * d^{-1}, beta = -a * d^{-1}, delta = 1, lam = c maps
    (a, b, c) to (0, 1, 1). -/
theorem coclass2_noncomm_normalize (a b c : K)
    (hc : c ≠ F.zero) (hd : F.add b (F.neg a) ≠ F.zero) :
    let d := F.add b (F.neg a)
    let alpha := F.mul c (F.inv d)
    let beta := F.neg (F.mul a (F.inv d))
    let a' := F.mul (F.add (F.mul alpha a) (F.mul beta c)) (F.inv c)
    let b' := F.mul (F.add (F.mul alpha b) (F.mul beta c)) (F.inv c)
    let c' := F.mul c (F.inv c)
    a' = F.zero ∧ b' = F.one ∧ c' = F.one := by
  dsimp only
  refine ⟨?_, ?_, F.mul_inv c hc⟩
  · have hstep : F.mul (F.neg (F.mul a (F.inv (F.add b (F.neg a))))) c =
        F.neg (F.mul (F.mul c (F.inv (F.add b (F.neg a)))) a) := by
      rw [neg_mul, F.mul_assoc, F.mul_comm (F.inv (F.add b (F.neg a))) c,
          ← F.mul_assoc, F.mul_comm a c, F.mul_assoc, F.mul_comm a (F.inv (F.add b (F.neg a))),
          ← F.mul_assoc]
    rw [hstep, F.add_neg, F.mul_comm, mul_zero]
  · have hstep : F.add (F.mul (F.mul c (F.inv (F.add b (F.neg a)))) b)
        (F.mul (F.neg (F.mul a (F.inv (F.add b (F.neg a))))) c) = c := by
      have h1 : F.mul (F.neg (F.mul a (F.inv (F.add b (F.neg a))))) c =
          F.mul (F.mul c (F.inv (F.add b (F.neg a)))) (F.neg a) := by
        rw [neg_mul, mul_neg, F.mul_assoc, F.mul_comm (F.inv (F.add b (F.neg a))) c,
            ← F.mul_assoc, F.mul_comm a c, F.mul_assoc, F.mul_comm a (F.inv (F.add b (F.neg a))),
            ← F.mul_assoc]
      rw [h1, ← F.left_distrib, F.mul_assoc, inv_mul F _ hd, mul_one]
    rw [hstep, F.mul_inv c hc]

end FieldLemmas

/-! ## 4. Exact Gaussian integer congruence P^T H P = 2 I_2 (Theorem 5a) -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

def GaussInt.add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def GaussInt.sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def GaussInt.mul (x y : GaussInt) : GaussInt :=
  ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩

def gZero : GaussInt := ⟨0, 0⟩
def gOne  : GaussInt := ⟨1, 0⟩
def gTwo  : GaussInt := ⟨2, 0⟩
def gI    : GaussInt := ⟨0, 1⟩
def gNegI : GaussInt := ⟨0, -1⟩

/-- P = [[1, i], [1, -i]], H = [[0, 1], [1, 0]]. -/
def matP (i j : Fin 2) : GaussInt :=
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => gOne
  | ⟨0, _⟩, ⟨1, _⟩ => gI
  | ⟨1, _⟩, ⟨0, _⟩ => gOne
  | ⟨1, _⟩, ⟨1, _⟩ => gNegI

def matH (i j : Fin 2) : GaussInt :=
  if i = j then gZero else gOne

def gMatMul2 (A B : Fin 2 → Fin 2 → GaussInt) (i j : Fin 2) : GaussInt :=
  GaussInt.add
    (GaussInt.mul (A i ⟨0, by decide⟩) (B ⟨0, by decide⟩ j))
    (GaussInt.mul (A i ⟨1, by decide⟩) (B ⟨1, by decide⟩ j))

def gMatT2 (A : Fin 2 → Fin 2 → GaussInt) (i j : Fin 2) : GaussInt := A j i

theorem gaussian_congruence_H_to_2I2 (i j : Fin 2) :
    gMatMul2 (gMatMul2 (gMatT2 matP) matH) matP i j =
      (if i = j then gTwo else gZero) := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl

theorem gaussian_det_P :
    GaussInt.sub
      (GaussInt.mul (matP ⟨0, by decide⟩ ⟨0, by decide⟩) (matP ⟨1, by decide⟩ ⟨1, by decide⟩))
      (GaussInt.mul (matP ⟨0, by decide⟩ ⟨1, by decide⟩) (matP ⟨1, by decide⟩ ⟨0, by decide⟩))
      = ⟨0, -2⟩ := rfl

/-! ## 5. Anisotropy of u^2 + v^2 over Z, F_3, F_7 vs isotropy of 2uv (Theorem 5a) -/

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    have h : (Int.ofNat n) * (Int.ofNat n) = ((n * n : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := rfl
    rw [h]
    exact Int.natCast_nonneg ((n + 1) * (n + 1))

theorem sum_sq_zero_int (u v : Int) (h : u * u + v * v = 0) : u = 0 ∧ v = 0 := by
  have hu : 0 ≤ u * u := int_mul_self_nonneg u
  have hv : 0 ≤ v * v := int_mul_self_nonneg v
  have hu0 : u * u = 0 := by omega
  have hv0 : v * v = 0 := by omega
  exact ⟨Int.mul_eq_zero.mp hu0 |>.elim id id, Int.mul_eq_zero.mp hv0 |>.elim id id⟩

theorem sum_sq_anisotropic_mod3 :
    ∀ u v : Fin 3, (u.val * u.val + v.val * v.val) % 3 = 0 → u.val = 0 ∧ v.val = 0 := by
  decide

theorem sum_sq_anisotropic_mod7 :
    ∀ u v : Fin 7, (u.val * u.val + v.val * v.val) % 7 = 0 → u.val = 0 ∧ v.val = 0 := by
  decide

theorem hyperbolic_isotropic_witness :
    ∃ u v : Int, (u ≠ 0 ∨ v ≠ 0) ∧ 2 * u * v = 0 :=
  ⟨1, 0, Or.inl (by decide), by decide⟩

/-! ## 6. Unordered real signature pair injectivity (Theorem 5b) -/

theorem signature_pair_injective (r s1 s2 : Nat)
    (h1 : 2 * s1 ≤ r - 1) (h2 : 2 * s2 ≤ r - 1)
    (heq : (r - 1 - s1 = r - 1 - s2 ∧ s1 = s2) ∨ (r - 1 - s1 = s2 ∧ s1 = r - 1 - s2)) :
    s1 = s2 := by
  omega

/-! ## 7. Even-dimension square-class determinant invariance (Theorem 5c) -/

theorem det_square_class_even (detP detM detM' lam : Int) (k : Nat)
    (h : (detP * detP) * detM' = lam ^ (2 * k) * detM) :
    (detP * detP) * detM' = (lam ^ k * lam ^ k) * detM := by
  have hpow : lam ^ (2 * k) = lam ^ k * lam ^ k := by
    rw [show 2 * k = k + k by omega, Int.pow_add]
  rw [hpow] at h
  exact h

/-! ## 8. Exact 4x4 all-integer congruences for A1, A2, A3 (Theorem 5c) -/

def matA1 : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

def matA2 : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩ | ⟨1, _⟩, ⟨1, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨3, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

def matA3 : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

def matP1 : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 1  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => 1  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1  | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨0, _⟩ => 1  | ⟨3, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

def matP2 : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨1, _⟩ => 1  | ⟨0, _⟩, ⟨2, _⟩ => -1 | ⟨0, _⟩, ⟨3, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1  | ⟨2, _⟩, ⟨2, _⟩ => 1  | ⟨2, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨3, _⟩ => 1
  | _, _ => 0

def matP3 : Fin 4 → Fin 4 → Int
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1  | ⟨1, _⟩, ⟨1, _⟩ => -1 | ⟨1, _⟩, ⟨2, _⟩ => -1 | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1  | ⟨2, _⟩, ⟨3, _⟩ => -2
  | ⟨3, _⟩, ⟨1, _⟩ => 1  | ⟨3, _⟩, ⟨2, _⟩ => 1  | ⟨3, _⟩, ⟨3, _⟩ => -1
  | _, _ => 0

def matMul4 (A B : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int :=
  A i ⟨0, by decide⟩ * B ⟨0, by decide⟩ j +
  A i ⟨1, by decide⟩ * B ⟨1, by decide⟩ j +
  A i ⟨2, by decide⟩ * B ⟨2, by decide⟩ j +
  A i ⟨3, by decide⟩ * B ⟨3, by decide⟩ j

def matT4 (A : Fin 4 → Fin 4 → Int) (i j : Fin 4) : Int := A j i

def diag4 (d0 d1 d2 d3 : Int) (i j : Fin 4) : Int :=
  if i = j then
    match i with
    | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1 | ⟨2, _⟩ => d2 | ⟨3, _⟩ => d3
  else 0

theorem integer_congruence_A1 (i j : Fin 4) :
    matMul4 (matMul4 (matT4 matP1) matA1) matP1 i j = diag4 2 (-2) 2 (-2) i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl

theorem integer_congruence_A2 (i j : Fin 4) :
    matMul4 (matMul4 (matT4 matP2) matA2) matP2 i j = diag4 1 2 (-2) (-2) i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl

theorem integer_congruence_A3 (i j : Fin 4) :
    matMul4 (matMul4 (matT4 matP3) matA3) matP3 i j = diag4 1 (-1) 1 (-3) i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
  | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl

/-- Exact 4x4 determinant via Leibniz sum over the 24 permutations of Fin 4. -/
def det3 (a b c d e f g h k : Int) : Int :=
  a * (e * k - f * h) - b * (d * k - f * g) + c * (d * h - e * g)

def det4 (M : Fin 4 → Fin 4 → Int) : Int :=
  let m (i j : Nat) (hi : i < 4 := by decide) (hj : j < 4 := by decide) := M ⟨i, hi⟩ ⟨j, hj⟩
  m 0 0 * det3 (m 1 1) (m 1 2) (m 1 3) (m 2 1) (m 2 2) (m 2 3) (m 3 1) (m 3 2) (m 3 3)
  - m 0 1 * det3 (m 1 0) (m 1 2) (m 1 3) (m 2 0) (m 2 2) (m 2 3) (m 3 0) (m 3 2) (m 3 3)
  + m 0 2 * det3 (m 1 0) (m 1 1) (m 1 3) (m 2 0) (m 2 1) (m 2 3) (m 3 0) (m 3 1) (m 3 3)
  - m 0 3 * det3 (m 1 0) (m 1 1) (m 1 2) (m 2 0) (m 2 1) (m 2 2) (m 3 0) (m 3 1) (m 3 2)

theorem det_A1_eq_1 : det4 matA1 = 1 := rfl
theorem det_A2_eq_2 : det4 matA2 = 2 := rfl
theorem det_A3_eq_3 : det4 matA3 = 3 := rfl
theorem det_P1_eq_neg4 : det4 matP1 = -4 := rfl
theorem det_P2_eq_neg2 : det4 matP2 = -2 := rfl
theorem det_P3_eq_1 : det4 matP3 = 1 := rfl

end CoclassResolution
