import Mathlib
import Background.JordanHerstein
import Research.BraidedSymDeriv.Basic

/-!
# The Leibniz defect and Proposition 3.2

This module contains the defect computations of Section 3 of
[Adrabi2026, v85]: the Hochschild cocycle identity of the defect, the two
halves of Proposition 3.2, and the inner-derivation part of Remark 3.3.
The definition of the defect itself lives in `Basic.lean`.

## Contents

* `leibnizDefect_comm`, `leibnizDefect_cocycle`: the defect is symmetric in a
  commutative ring and satisfies `δE = 0`.
* `twisted_defect_sq_zero`: the mixed-parity step of Theorem 4.1.
* `defect_twisted`, `defect_equivariant`, `defect_same_parity`,
  `defect_mixed_parity`: the parity computations used by Theorem 4.1.
* `prop_defect_aut`, `prop_defect_anti`: Proposition 3.2 (i) and (ii).
* `der_twisted_iff_comm`: Remark 3.3, the derivation case.

No `sorry`, no `native_decide`.
-/

open BraidedSymDeriv

namespace BraidedSymDeriv

variable {A : Type*} [Ring A]

/-! ## The defect in a commutative ring -/

/-- The defect is symmetric in a commutative ring. -/
theorem leibnizDefect_comm {R : Type*} [CommRing R] (D : R → R) (a b : R) :
    leibnizDefect D a b = leibnizDefect D b a := by
  unfold leibnizDefect Ed
  rw [mul_comm a b]
  ring

/-- The Hochschild 2-cocycle identity for the Leibniz defect, `δE = 0`:
`a E(b,c) - E(ab,c) + E(a,bc) - E(a,b) c = 0`. It holds for every map `D`
because `E = -δD` and `δδ = 0`. -/
theorem leibnizDefect_cocycle {R : Type*} [CommRing R] (D : R → R) (a b c : R) :
    a * leibnizDefect D b c - leibnizDefect D (a * b) c + leibnizDefect D a (b * c)
      - leibnizDefect D a b * c = 0 := by
  unfold leibnizDefect Ed
  rw [mul_assoc a b c]
  ring

/-- The mixed-parity step of the commutative twisted Herstein theorem.
`e` is the Leibniz defect of `D` at `(x, y)`. The hypotheses are the
vanishing of the defect on the three same-parity pairs `(e, xy)`, `(e, y)`
and `(x, ey)`. The conclusion is `e * e = 0`. The proof applies the cocycle
identity at `(e, x, y)` and at `(x, e, y)`. -/
theorem twisted_defect_sq_zero {R : Type*} [CommRing R] (D : R → R) (x y : R)
    (h2 : leibnizDefect D (leibnizDefect D x y) (x * y) = 0)
    (h3 : leibnizDefect D (leibnizDefect D x y) y = 0)
    (h4 : leibnizDefect D x (leibnizDefect D x y * y) = 0) :
    leibnizDefect D x y * leibnizDefect D x y = 0 := by
  have c1 := leibnizDefect_cocycle D (leibnizDefect D x y) x y
  have c2 := leibnizDefect_cocycle D x (leibnizDefect D x y) y
  rw [mul_comm x (leibnizDefect D x y)] at c2
  have hs := leibnizDefect_comm D (leibnizDefect D x y) x
  linear_combination c1 - h2 + y * hs - c2 + x * h3 + h4

/-! ## The parity computations of Theorem 4.1 -/

section Full

variable {A : Type*} [CommRing A]

/-- Proposition 3.2(i) for a commutative ring: the twisted identity
gives `E(x,y) + α(E(y,x)) = 0`. -/
theorem defect_twisted (α : A ≃+* A) (D : A →+ A) (hDα : ∀ x, D (α x) = α (D x))
    (h : ∀ x y, D (x * y + α (y * x)) = D x * y + α (y * D x) + (x * D y + α (D y * x)))
    (x y : A) : leibnizDefectHom D x y + α (leibnizDefectHom D y x) = 0 := by
  unfold leibnizDefectHom Ed
  have h' := h x y
  rw [map_add, hDα] at h'
  simp only [map_sub, map_mul] at h' ⊢
  linear_combination h'

/-- `E` is equivariant when `D` commutes with `α`. -/
theorem defect_equivariant (α : A ≃+* A) (D : A →+ A) (hDα : ∀ x, D (α x) = α (D x))
    (x y : A) : α (leibnizDefectHom D x y) = leibnizDefectHom D (α x) (α y) := by
  unfold leibnizDefectHom Ed
  have hm : α x * α y = α (x * y) := (map_mul α x y).symm
  rw [hm, hDα, hDα, hDα, map_sub, map_sub, map_mul α (D x) y, map_mul α x (D y)]

/-- Same parity (`α x = s x`, `α y = s y`, `s = ±1`): the defect vanishes. -/
theorem defect_same_parity (α : A ≃+* A) (D : A →+ A) (h2 : IsUnit (2 : A))
    (hDα : ∀ x, D (α x) = α (D x))
    (h : ∀ x y, D (x * y + α (y * x)) = D x * y + α (y * D x) + (x * D y + α (D y * x)))
    (x y : A) (s : A) (hs : s = 1 ∨ s = -1) (hx : α x = s * x) (hy : α y = s * y) :
    leibnizDefect (D : A → A) x y = 0 := by
  have h1 := defect_twisted α D hDα h x y
  change leibnizDefect (D : A → A) x y + α (leibnizDefect (D : A → A) y x) = 0 at h1
  rw [leibnizDefect_comm (D : A → A) y x] at h1
  have h3 := defect_equivariant α D hDα x y
  have h4 : α (leibnizDefect (D : A → A) x y) = leibnizDefect (D : A → A) x y := by
    rw [show α (leibnizDefect (D : A → A) x y)
        = leibnizDefect (D : A → A) (α x) (α y) from h3]
    rcases hs with rfl | rfl
    · rw [hx, hy, one_mul, one_mul]
    · rw [hx, hy]
      unfold leibnizDefect Ed
      rw [neg_one_mul, neg_one_mul, neg_mul_neg, map_neg, map_neg]
      ring
  rw [h4] at h1
  exact (h2.mul_right_eq_zero).mp (by rw [two_mul]; exact h1)

/-- Mixed parity (`α x = x`, `α y = -y`): the defect vanishes in a reduced ring. -/
theorem defect_mixed_parity [IsReduced A] (α : A ≃+* A) (D : A →+ A) (h2 : IsUnit (2 : A))
    (hDα : ∀ x, D (α x) = α (D x))
    (h : ∀ x y, D (x * y + α (y * x)) = D x * y + α (y * D x) + (x * D y + α (D y * x)))
    (x y : A) (hx : α x = x) (hy : α y = -y) :
    leibnizDefect (D : A → A) x y = 0 := by
  have h1 := defect_twisted α D hDα h x y
  change leibnizDefect (D : A → A) x y + α (leibnizDefect (D : A → A) y x) = 0 at h1
  rw [leibnizDefect_comm (D : A → A) y x] at h1
  have hz : α (leibnizDefect (D : A → A) x y) = -leibnizDefect (D : A → A) x y :=
    eq_neg_of_add_eq_zero_right h1
  have e2 := defect_same_parity α D h2 hDα h (leibnizDefect (D : A → A) x y) (x * y)
    (-1) (Or.inr rfl) (by rw [hz]; ring) (by rw [map_mul, hx, hy]; ring)
  have e3 := defect_same_parity α D h2 hDα h (leibnizDefect (D : A → A) x y) y
    (-1) (Or.inr rfl) (by rw [hz]; ring) (by rw [hy]; ring)
  have e4 := defect_same_parity α D h2 hDα h x (leibnizDefect (D : A → A) x y * y)
    1 (Or.inl rfl) (by rw [hx]; ring) (by rw [map_mul, hz, hy]; ring)
  have hsq := twisted_defect_sq_zero D x y e2 e3 e4
  exact IsReduced.eq_zero _ ⟨2, by rw [pow_two]; exact hsq⟩

end Full

/-! ## Proposition 3.2, general rings -/

section PropDefect

variable {R : Type*} [Ring R]

/-- Proposition 3.2(i): for an automorphism `α`, a map `D` commuting with `α`
satisfies the `σ_α`-identity iff `E(x,y) + α(E(y,x)) = 0`. -/
theorem prop_defect_aut (α : R ≃+* R) (D : R →+ R) (hDα : ∀ x, D (α x) = α (D x)) :
    (∀ x y, D (x * y + α (y * x)) = D x * y + α (y * D x) + (x * D y + α (D y * x)))
      ↔ ∀ x y, leibnizDefectHom D x y + α (leibnizDefectHom D y x) = 0 := by
  constructor
  · intro h x y
    have h' := h x y
    rw [map_add, hDα, ← sub_eq_zero] at h'
    unfold leibnizDefectHom Ed
    rw [map_sub, map_sub, ← h']
    abel
  · intro h x y
    have h' := h x y
    unfold leibnizDefectHom Ed at h'
    rw [map_sub, map_sub] at h'
    rw [map_add, hDα, ← sub_eq_zero, ← h']
    abel

/-- Proposition 3.2(ii): for an anti-automorphism `α`, the identity is
`E(x,y) + α(E(x,y)) = 0`. -/
theorem prop_defect_anti (α : R →+ R) (hmul : ∀ x y, α (x * y) = α y * α x)
    (D : R →+ R) (hDα : ∀ x, D (α x) = α (D x)) :
    (∀ x y, D (x * y + α y * α x) = D x * y + α y * α (D x) + (x * D y + α (D y) * α x))
      ↔ ∀ x y, leibnizDefectHom D x y + α (leibnizDefectHom D x y) = 0 := by
  constructor
  · intro h x y
    have h' := h x y
    rw [← hmul x y, ← hmul (D x) y, ← hmul x (D y), map_add, hDα, ← sub_eq_zero] at h'
    unfold leibnizDefectHom Ed
    rw [map_sub, map_sub, ← h']
    abel
  · intro h x y
    have h' := h x y
    unfold leibnizDefectHom Ed at h'
    rw [map_sub, map_sub] at h'
    rw [← hmul x y, ← hmul (D x) y, ← hmul x (D y), map_add, hDα, ← sub_eq_zero, ← h']
    abel

end PropDefect

/-! ## Remark 3.3: the derivation case -/

/-- Remark 3.3: an additive map satisfying the Leibniz rule satisfies the
`σ_α`-twisted identity exactly when it commutes with `α`. -/
theorem der_twisted_iff_comm {R : Type*} [Ring R] (α : R ≃+* R) (D : R →+ R)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    (∀ x y, D (x * y + α (y * x)) = D x * y + α (y * D x) + (x * D y + α (D y * x)))
      ↔ ∀ z, D (α z) = α (D z) := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [one_mul, mul_one, one_mul] at h
    exact left_eq_add.mp h
  constructor
  · intro h z
    have hz := h 1 z
    rw [one_mul, mul_one, h1, zero_mul, mul_zero, map_zero, zero_add, one_mul, mul_one,
      map_add] at hz
    rw [zero_add] at hz
    exact add_left_cancel hz
  · intro h x y
    rw [map_add, h (y * x), hD x y, hD y x, map_add, map_mul, map_mul]
    abel

/-! ## The Jordan derivations through the defect -/

/-- A linear map is a Jordan derivation exactly when its defect is
antisymmetric: `E_D(x,y) + E_D(y,x) = 0` for all `x, y`. This is the
computation displayed in the paper after the cocycle identity (Remark
`rem:jordan-defect` of v86). -/
theorem jordan_iff_defect_sum (D : A →+ A) :
    BraidedSymDeriv.JordanDerivation D
      ↔ ∀ x y, leibnizDefectHom D x y + leibnizDefectHom D y x = 0 := by
  constructor
  · intro h x y
    have hxy := h x y
    rw [map_add] at hxy
    unfold leibnizDefectHom Ed
    linear_combination (norm := noncomm_ring) hxy
  · intro h x y
    have hxy := h x y
    unfold leibnizDefectHom Ed at hxy
    rw [map_add]
    linear_combination (norm := noncomm_ring) hxy

/-- The square identity linearises to the Jordan condition in every
characteristic (Appendix, "The two Jordan forms"). This is
`Background.JordanHerstein.jder_of_hersteinJordan`, not a second proof. -/
theorem jordan_of_square (D : A →+ A)
    (h : ∀ x, D (x * x) = D x * x + x * D x) :
    BraidedSymDeriv.JordanDerivation D := by
  have h' : Background.JordanHerstein.hersteinJordan D := h
  have hJ : Background.JordanHerstein.JDer D :=
    Background.JordanHerstein.jder_of_hersteinJordan h'
  intro x y
  have hthis := hJ x y
  simp only [Background.JordanHerstein.JDer, Background.JordanHerstein.jordan, map_add] at hthis
  rw [map_add, hthis]
  abel

#print axioms prop_defect_aut
#print axioms prop_defect_anti
#print axioms der_twisted_iff_comm
#print axioms jordan_iff_defect_sum
#print axioms jordan_of_square

end BraidedSymDeriv
