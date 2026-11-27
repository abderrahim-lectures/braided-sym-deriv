import Mathlib

/-!
# The example of Section 4: `K[t]` with `α(t) = -t`

The paper uses `A = K[t]`, `α(t) = -t`, to show that the hypotheses of
Theorem 4.1 can be met with a nonzero derivation. This module proves the
concrete claim: `t d/dt` is a derivation of `K[t]`, it commutes with `α`, and
it is nonzero.

No `sorry`, no `native_decide`.
-/

open Polynomial

noncomputable section

namespace KtExample

variable {K : Type*} [Field K]

/-- The involution `α(f) = f(-t)`. -/
def alpha (f : K[X]) : K[X] := f.comp (-X)

theorem alpha_add (f g : K[X]) : alpha (f + g) = alpha f + alpha g := by
  simp only [alpha, add_comp]

theorem alpha_mul (f g : K[X]) : alpha (f * g) = alpha f * alpha g := by
  simp only [alpha, mul_comp]

theorem alpha_one : alpha (1 : K[X]) = 1 := by
  simp only [alpha, one_comp]

theorem alpha_involutive (f : K[X]) : alpha (alpha f) = f := by
  unfold alpha
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

/-- The derivation `f ↦ t f'`. -/
def deriv (f : K[X]) : K[X] := X * derivative f

theorem deriv_leibniz (f g : K[X]) :
    deriv (f * g) = deriv f * g + f * deriv g := by
  unfold deriv
  rw [derivative_mul]
  ring

/-- `t d/dt` commutes with `α(t) = -t`. -/
theorem deriv_comm_alpha (f : K[X]) : alpha (deriv f) = deriv (alpha f) := by
  unfold deriv alpha
  rw [mul_comp, derivative_comp, derivative_neg, derivative_X, X_comp]
  simp only [neg_one_mul]
  ring

/-- The derivation `t d/dt` is nonzero. -/
theorem deriv_ne_zero : deriv (X : K[X]) ≠ 0 := by
  simp only [deriv, derivative_X, mul_one]
  exact Polynomial.X_ne_zero

end KtExample

#print axioms KtExample.deriv_leibniz
#print axioms KtExample.deriv_comm_alpha
