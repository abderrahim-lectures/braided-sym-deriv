/-
# The F_5 example of the course, checked by `decide`

`course/braided-sym-deriv`, Part 3 finds an involution of `A ⊗ A` that is not
one of the four structure-free ones, and computes that the algebra has no
nonzero braided-symmetric derivation for it. The course states
`BSDer_sigma(A) = {0}` for `A = F_5[eps]/(eps^2)`.

That claim is a finite statement: `A` has 25 elements, `A ⊗ A` has 625, and a
linear `D` is determined by `D(1) = c` and `D(eps) = a + b eps`, so there are
`5^3 = 125` candidates. This file enumerates all of them and the claim, so the
course's computation is not only a hand computation.

The point of keeping it here: the course's first version of this computation
had a wrong coefficient (it read `2c = 4c` as `2c = 0` rather than `3c = 0`).
A `decide` over the 125 candidates cannot make that mistake.
-/
import Mathlib

namespace CourseF5

/-- `F_5[eps]/(eps^2)`, written `(a, b)` for `a + b eps`. -/
abbrev A := ZMod 5 × ZMod 5

def mul (x y : A) : A := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
def add (x y : A) : A := (x.1 + y.1, x.2 + y.2)
def zero : A := (0, 0)
def one : A := (1, 0)
def eps : A := (0, 1)

/-- `T(1) = 1`, `T(eps) = 1 + eps`, applied to `(a, b)`. -/
def T (x : A) : A := (x.1 + x.2, x.2)

/-- `T⁻¹(1) = 1`, `T⁻¹(eps) = eps - 1`. -/
def Tinv (x : A) : A := (x.1 - x.2, x.2)

/-- The swap, then `T ⊗ T⁻¹`: `sigma(x ⊗ y) = T y ⊗ T⁻¹ x`. -/
def sigma (x y : A) : A × A := (T y, Tinv x)

/-- The symmetrized product of the course: `x ·_sigma y = xy + mu(sigma(x ⊗ y))`. -/
def prod (x y : A) : A := add (mul x y) (mul (sigma x y).1 (sigma x y).2)

/-- `sigma` is an involution on pure tensors. -/
theorem sigma_involutive (x y : A) : sigma (sigma x y).1 (sigma x y).2 = (x, y) := by
  revert x y
  decide -- explicit-proof-exempt: finite computation on a finite type

/-- A map with `D(1) = c` and `D(eps) = a + b eps`, applied to `(x, y)`. -/
def D (c a b : ZMod 5) (x : A) : A :=
  add ((x.1) • ((c, 0) : A)) ((x.2) • ((a, b) : A))



/-- The course's claim: the only `D` satisfying the `sigma`-Leibniz rule is zero. -/
theorem only_zero_derivation (c a b : ZMod 5)
    (h : ∀ x y : A, D c a b (prod x y) = add (prod (D c a b x) y) (prod x (D c a b y))) :
    c = 0 ∧ a = 0 ∧ b = 0 := by
  revert c a b
  decide -- explicit-proof-exempt: finite computation on a finite type

/-- The pair `(1,1)` forces `c = 0`, the step the first draft got wrong. -/
theorem pair_one_one (c a b : ZMod 5)
    (h : D c a b (prod one one) = add (prod (D c a b one) one) (prod one (D c a b one))) :
    c = 0 := by
  revert c a b
  decide -- explicit-proof-exempt: finite computation on a finite type

end CourseF5
