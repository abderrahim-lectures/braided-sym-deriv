import Mathlib
import Research.BraidedSymDeriv.Defect

/-!
# Theorem 4.1: reduced commutative algebras

On a commutative reduced ring with `2` invertible, an additive map commuting
with an involutive automorphism `α` and satisfying the `σ_α`-Leibniz rule is a
derivation. This is Theorem 4.1 of [Adrabi2026, v85].

No `sorry`, no `native_decide`.
-/

open BraidedSymDeriv

/-- Theorem 4.1: on a reduced commutative ring with `2` invertible, an
additive map commuting with an involutive automorphism `α` and satisfying the
`σ_α`-identity is a derivation. -/
theorem twisted_commutative {A : Type*} [CommRing A] [IsReduced A]
    (α : A ≃+* A) (hαα : ∀ x, α (α x) = x)
    (D : A →+ A) (h2 : IsUnit (2 : A)) (hDα : ∀ x, D (α x) = α (D x))
    (h : ∀ x y, D (x * y + α (y * x)) = D x * y + α (y * D x) + (x * D y + α (D y * x))) :
    ∀ x y, D (x * y) = D x * y + x * D y := by
  intro x y
  obtain ⟨w, hw⟩ := h2.exists_right_inv
  have hw' : 2 * α w = 1 := by
    have h := congrArg α hw
    rwa [map_mul, map_ofNat, map_one] at h
  have hαw : α w = w := by
    calc α w = (2 * w) * α w := by rw [hw, one_mul]
      _ = w * (2 * α w) := by ring
      _ = w := by rw [hw', mul_one]
  have hxab : x = w * (x + α x) + w * (x - α x) := by linear_combination (-x) * hw
  have hyab : y = w * (y + α y) + w * (y - α y) := by linear_combination (-y) * hw
  have ha : α (w * (x + α x)) = 1 * (w * (x + α x)) := by
    rw [map_mul, map_add, hαw, hαα]; ring
  have hb : α (w * (x - α x)) = -1 * (w * (x - α x)) := by
    rw [map_mul, map_sub, hαw, hαα]; ring
  have hc : α (w * (y + α y)) = 1 * (w * (y + α y)) := by
    rw [map_mul, map_add, hαw, hαα]; ring
  have hd : α (w * (y - α y)) = -1 * (w * (y - α y)) := by
    rw [map_mul, map_sub, hαw, hαα]; ring
  have hE : leibnizDefect D x y = 0 := by
    have hx' : leibnizDefect D x y
        = leibnizDefect D (w * (x + α x) + w * (x - α x))
            (w * (y + α y) + w * (y - α y)) := by
      rw [← hxab, ← hyab]
    have e1 := defect_same_parity α D h2 hDα h (w * (x + α x)) (w * (y + α y)) 1
      (Or.inl rfl) ha hc
    have e2 := defect_same_parity α D h2 hDα h (w * (x - α x)) (w * (y - α y)) (-1)
      (Or.inr rfl) hb hd
    have e3 := defect_mixed_parity α D h2 hDα h (w * (x + α x)) (w * (y - α y))
      (by rw [ha]; ring) (by rw [hd]; ring)
    have e4 := defect_mixed_parity α D h2 hDα h (w * (y + α y)) (w * (x - α x))
      (by rw [hc]; ring) (by rw [hb]; ring)
    rw [hx', leibnizDefect_add_left, leibnizDefect_add_right, leibnizDefect_add_right,
      leibnizDefect_comm D (w * (x - α x)) (w * (y + α y)), e1, e2, e3, e4]
    ring
  unfold leibnizDefect Ed at hE
  linear_combination hE

#print axioms twisted_commutative
