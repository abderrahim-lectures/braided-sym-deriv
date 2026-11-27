import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The basic layer of "Braided-Symmetric Derivations of Algebras" (v85)

Definitions and basic lemmas for braided-symmetric derivations of algebras,
following [Adrabi2026, §2–§3]. The modules that state the paper's general
results (`Defect`, `Theorem41`, `Examples`, `Paper`) import this one. The
standalone computational modules (`Remark25`, `Remark46`, `Dimensions`,
`QuaternionConj`, `QuaternionDim`) keep their own concrete coordinate
tables, since they compute on finite models rather than on the general
definitions.

The paper's `σ : A ⊗ A → A ⊗ A` is encoded here as a binary map
`σ : A → A → A`; this is lossy (it forgets the tensor structure), which is why
the classification of the involutions `σ` themselves lives in `Remark25.lean`
in the matrix form of `V ⊗ V`, not in this file.

## Main definitions

* `symmetrizedProduct`: `x ·_σ y = xy + σ x y * σ y x` (Definition 2.1).
* `BraidedSymmetricDerivation`: the Leibniz rule for `·_σ` (Definition 2.1).
* `JordanDerivation`: `D(x∘y) = D(x)∘y + x∘D(y)` with `x∘y = xy+yx`.
* `Der`, `Inn`, `innerDerivation`: derivations and inner derivations.
* `leibnizDefect`, `Ed`: the Leibniz defect `E_D(x,y) = D(xy) - D(x)y - xD(y)`
  (Definition 1.1), bundled and unbundled.
* `Comm`, `TwistedAlpha`, `TwistedAlphaAnti`: the twisted identity of
  Definition 2.1 and Section 3.

Mathlib's `Derivation` is bridged by `der_of_mathlibDerivation`. TauCeti's
`jordanInnerDerivation` is an inner derivation of a Jordan algebra; it does not
cover the associative-ring setting used here, where the Jordan product is the
symmetrized product `xy + yx` of an associative ring.

## References

* [Adrabi2026] Adrabi, "Braided-Symmetric Derivations of Algebras", v85.
-/

-- A ranges over any (possibly noncommutative) ring; every definition below is
-- stated for this fixed but arbitrary A.
--
-- The whole module lives in the `BraidedSymDeriv` namespace: the root-namespace
-- `LieDerivation` of earlier versions clashed with
-- `Mathlib.Algebra.Lie.Derivation.Basic` and made this module unimportable
-- alongside Mathlib (the two mutually unimportable halves of the development).
namespace BraidedSymDeriv

variable {A : Type*} [Ring A]

/-! ## The σ-symmetrized product -/

/-- The σ-symmetrized product: x ·_σ y = xy + σ(x,y)·σ(y,x). -/
def symmetrizedProduct (σ : A → A → A) (x y : A) : A :=
  -- Definition 2.1 in the paper: the ordinary product xy plus the product of
  -- the two braiding outputs σ(x,y) and σ(y,x), in that order.
  x * y + σ x y * σ y x

/-- The standard braiding σ(x⊗y) = y⊗x, written as a binary map σ(x,y) = y. -/
def standardBraiding (_x _y : A) : A := _y
-- standardBraiding never reads its first argument: the swap braiding on a
-- pure tensor x⊗y returns y⊗x, and a binary map σ(x,y) representing that
-- output's "second factor" is exactly the constant-in-x projection onto y.

@[simp] theorem symmetrizedProduct_std (x y : A) :
    symmetrizedProduct standardBraiding x y = x * y + y * x := rfl
-- Unfolds standardBraiding: standardBraiding x y = y and standardBraiding y x = x,
-- so σ(x,y)·σ(y,x) reduces to y*x, giving xy + yx, the Jordan product.
-- `rfl` closes it because both sides reduce to the same normal form by
-- unfolding definitions alone, with no ring axiom needed.

/-! ## Braided-symmetric derivations -/

/-- D is a braided-symmetric derivation for braiding σ:
    D(x ·_σ y) = D(x) ·_σ y + x ·_σ D(y). -/
def BraidedSymmetricDerivation (σ : A → A → A) (D : A →+ A) : Prop :=
  -- Definition 2.1 in the paper, equation (eq:sigma-leibniz): the additive
  -- map D satisfies the Leibniz rule with respect to ·_σ instead of ·.
  ∀ x y : A, D (symmetrizedProduct σ x y) =
    symmetrizedProduct σ (D x) y + symmetrizedProduct σ x (D y)

/-! ## Jordan derivations -/

/-- D(x∘y) = D(x)∘y + x∘D(y) where x∘y = xy+yx (Remark 2.4). -/
def JordanDerivation (D : A →+ A) : Prop :=
  -- The classical Jordan-derivation identity, written out with the Jordan
  -- product xy+yx expanded on both sides rather than left as x∘y, so this
  -- definition does not itself depend on `symmetrizedProduct`.
  ∀ x y : A, D (x * y + y * x) = D x * y + x * D y + D y * x + y * D x

/-- (Remark 2.4) Braided-symmetric derivations for the standard
    braiding are exactly Jordan derivations. -/
theorem jordanDerivation_of_braidedSymmetricDerivation_std {D : A →+ A} :
    BraidedSymmetricDerivation standardBraiding D → JordanDerivation D := by
  -- Forward direction of Remark 2.4: σ = τ (standard swap) gives ⊆.
  intro h x y
  -- h : BraidedSymmetricDerivation standardBraiding D, instantiated below at
  -- the pair (x, y) we need for the current goal.
  have hxy := h x y
  -- Rewrite hxy's occurrences of symmetrizedProduct standardBraiding using
  -- the `rfl`-lemma above, turning it into a statement about xy+yx directly.
  simp only [symmetrizedProduct_std] at hxy
  -- hxy : D (x * y + y * x) = D x * y + y * D x + (x * D y + D y * x)
  -- goal : D (x * y + y * x) = D x * y + x * D y + D y * x + y * D x
  rw [hxy]
  -- goal : D x * y + y * D x + (x * D y + D y * x) = D x * y + x * D y + D y * x + y * D x
  -- The two sides are equal only up to reassociation and reordering of an
  -- additive commutative group; `abel_nf` normalizes both sides and closes
  -- the goal by reflexivity on the normal form (the underlying operation is
  -- addition in A, which is commutative, unlike the ring's multiplication).
  abel_nf

/-- (Remark 2.4, converse) Jordan derivations are braided-symmetric
    derivations for the standard braiding. -/
theorem braidedSymmetricDerivation_of_jordanDerivation_std {D : A →+ A} :
    JordanDerivation D → BraidedSymmetricDerivation standardBraiding D := by
  -- Converse direction of Remark 2.4: σ = τ gives ⊇, so together
  -- with the previous theorem, BSDer_τ(A) = JDer(A).
  intro h x y
  -- Unfold the goal's symmetrizedProduct standardBraiding occurrences first,
  -- before invoking h, so h x y can be matched against the resulting goal.
  simp only [symmetrizedProduct_std]
  -- goal : D (x * y + y * x) = D x * y + y * D x + (x * D y + D y * x)
  have hxy := h x y
  -- hxy : D (x * y + y * x) = D x * y + x * D y + D y * x + y * D x
  rw [hxy]
  -- goal : D x * y + x * D y + D y * x + y * D x = D x * y + y * D x + (x * D y + D y * x)
  -- Same reassociation-only gap as in the forward direction, closed the
  -- same way.
  abel_nf

/-! ## Derivations and inner derivations -/

/-- D is a derivation of (A, ·): D(xy) = D(x)y + xD(y). -/
def Der (D : A →+ A) : Prop :=
  -- The ordinary Leibniz rule, i.e. BraidedSymmetricDerivation for the
  -- identity braiding σ(x,y) = x (so ·_σ is 2xy) — stated
  -- directly rather than through symmetrizedProduct, matching how the
  -- paper first introduces Der(A) in the Introduction before Definition 2.1.
  ∀ x y : A, D (x * y) = D x * y + x * D y

/-- Inner derivation: D_a(x) = ax - xa. -/
def innerDerivation (a : A) : A →+ A :=
  -- AddMonoidHom.mk' packages the map x ↦ ax - xa together with a proof
  -- that it distributes over addition, which is what makes it a genuine
  -- A →+ A rather than a bare function.
  AddMonoidHom.mk' (fun x => a * x - x * a) fun x y => by noncomm_ring
  -- The additivity proof obligation is a(x+y)-(x+y)a = (ax-xa)+(ay-ya);
  -- `noncomm_ring` proves this by ring-normalizing both sides without
  -- assuming commutativity of multiplication (only the abelian group
  -- structure of + and the distributive laws are used).

/-- Inner derivation satisfies the Leibniz rule. -/
theorem innerDerivation_mem_Der (a : A) : Der (innerDerivation a) := by
  intro x y
  -- Unfold innerDerivation on both sides of the goal so the Leibniz-rule
  -- statement is phrased purely in terms of a, x, y and the ring operations.
  simp [innerDerivation]
  -- goal after simp: a*(x*y) - (x*y)*a = (a*x-x*a)*y + x*(a*y-y*a)
  -- This is the identity commutator [a,xy] = [a,x]y + x[a,y], a standard
  -- noncommutative-ring identity; `noncomm_ring` proves it by normalizing
  -- both sides as sums of monomials in a, x, y with signs, without
  -- commuting a past x or y.
  noncomm_ring

/-- Inner derivations form a subset of Der(A). -/
def Inn (D : A →+ A) : Prop :=
  -- D is inner iff it equals innerDerivation a for some a; this is an
  -- existence statement, not a subtype, matching the paper's Inn(A) as a
  -- subset of the ambient additive group of maps A →+ A.
  ∃ a : A, innerDerivation a = D

/-! ## The Leibniz defect (Definition 1.1) -/

/-- The Leibniz defect of an arbitrary map, `E_D(x,y) = D(xy) - D(x)y - xD(y)`.
This is the paper's Definition 1.1 without an additivity hypothesis, the form
used by the Section 3 computations. -/
def Ed (D : A → A) (x y : A) : A :=
  D (x * y) - D x * y - x * D y

/-- The Leibniz defect of a map, under the name the paper gives it.  Alias of
`Ed`; the bundled form for additive maps is `leibnizDefectHom`. -/
abbrev leibnizDefect (D : A → A) (x y : A) : A := Ed D x y

/-- The Leibniz defect of an additive map. -/
def leibnizDefectHom (D : A →+ A) (x y : A) : A := Ed D x y

/-- The defect is additive in the first argument. -/
theorem leibnizDefect_add_left (D : A →+ A) (a a' b : A) :
    leibnizDefect (D : A → A) (a + a') b
      = leibnizDefect (D : A → A) a b + leibnizDefect (D : A → A) a' b := by
  unfold leibnizDefect Ed
  rw [add_mul, map_add, map_add, add_mul]
  noncomm_ring

/-- The defect is additive in the second argument. -/
theorem leibnizDefect_add_right (D : A →+ A) (a b b' : A) :
    leibnizDefect (D : A → A) a (b + b')
      = leibnizDefect (D : A → A) a b + leibnizDefect (D : A → A) a b' := by
  unfold leibnizDefect Ed
  rw [mul_add, map_add, map_add, mul_add]
  noncomm_ring

/-- The defect of an additive map is determined by the unbundled defect. -/
theorem leibnizDefectHom_eq (D : A →+ A) (x y : A) :
    leibnizDefectHom D x y = Ed D x y := rfl

/-! ## The twisted identities of Section 3 -/

/-- `D` commutes with `α`. -/
def Comm (D : A →+ A) (α : A → A) : Prop := ∀ x, D (α x) = α (D x)

/-- The `σ_α`-twisted Leibniz identity for an automorphism `α`, in the expanded
form used in Proposition 3.2 and Theorem 4.1. -/
def TwistedAlpha (α : A →+* A) (D : A →+ A) : Prop :=
  ∀ x y, D (x * y + α (y * x)) = D x * y + α (y * D x) + (x * D y + α (D y * x))

/-- The `σ_α`-twisted Leibniz identity for an anti-automorphism `α`. -/
def TwistedAlphaAnti (α : A → A) (D : A →+ A) : Prop :=
  ∀ x y, D (x * y + α y * α x) = D x * y + α y * α (D x) + (x * D y + α (D y) * α x)

/-- (Remark 2.4) Every derivation is a Jordan derivation. -/
theorem Der.subset_JDer {D : A →+ A} (hD : Der D) : JordanDerivation D := by
  -- This is the classical inclusion Der(A) ⊆ JDer(A) restated categorically
  -- in the paper as the comparison between the identity braiding and the
  -- standard swap braiding (Introduction, paragraph after Def 3.1).
  intro x y
  have h1 := hD x y
  -- h1 : D (x * y) = D x * y + x * D y
  have h2 := hD y x
  -- h2 : D (y * x) = D y * x + y * D x
  -- Rewrite D(xy+yx) as D(xy) + D(yx) using additivity of D (map_add),
  -- then substitute h1 and h2 to expand both summands.
  rw [map_add D (x * y) (y * x), h1, h2]
  -- goal : D x * y + x * D y + (D y * x + y * D x)
  --        = D x * y + x * D y + D y * x + y * D x
  -- Purely a reassociation of a four-term sum; `abel_nf` normalizes and
  -- closes it, same pattern as the two proofs above.
  abel_nf

/-! ## The antisymmetrized product and Lie derivations -/

/-- The σ-antisymmetrized product: x ·_σ⁻ y = xy − σ(x,y)·σ(y,x). -/
def antisymmetrizedProduct (σ : A → A → A) (x y : A) : A :=
  x * y - σ x y * σ y x

@[simp] theorem antisymmetrizedProduct_std (x y : A) :
    antisymmetrizedProduct standardBraiding x y = x * y - y * x := rfl

/-- D is a braided-antisymmetric derivation for σ:
    D(x ·_σ⁻ y) = D(x) ·_σ⁻ y + x ·_σ⁻ D(y). -/
def BraidedAntisymmetricDerivation (σ : A → A → A) (D : A →+ A) : Prop :=
  ∀ x y : A, D (antisymmetrizedProduct σ x y) =
    antisymmetrizedProduct σ (D x) y + antisymmetrizedProduct σ x (D y)

/-- D([x,y]) = [D(x),y] + [x,D(y)] where [x,y] = xy − yx. -/
def LieDerivation (D : A →+ A) : Prop :=
  ∀ x y : A, D (x * y - y * x) = (D x * y - y * D x) + (x * D y - D y * x)

/-- Braided-antisymmetric derivations for the standard braiding are
    exactly Lie derivations. -/
theorem lieDerivation_iff_braidedAntisymmetricDerivation_std {D : A →+ A} :
    LieDerivation D ↔ BraidedAntisymmetricDerivation standardBraiding D := by
  constructor
  · intro h x y
    rw [antisymmetrizedProduct_std, antisymmetrizedProduct_std, antisymmetrizedProduct_std]
    exact h x y
  · intro h x y
    have hxy := h x y
    rw [antisymmetrizedProduct_std, antisymmetrizedProduct_std, antisymmetrizedProduct_std] at hxy
    exact hxy

/-- Every derivation is a Lie derivation. -/
theorem Der.subset_LDer {D : A →+ A} (hD : Der D) : LieDerivation D := by
  intro x y
  rw [map_sub D (x * y) (y * x), hD x y, hD y x]
  abel_nf

/-- A derivation vanishes on the unit. -/
theorem Der.map_one {D : A →+ A} (hD : Der D) : D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  -- h : D 1 = D 1 + D 1
  calc D 1 = D 1 + D 1 - D 1 := (add_sub_cancel_right (D 1) (D 1)).symm
    _ = D 1 - D 1 := by rw [← h]
    _ = 0 := sub_self (D 1)

/-- A derivation plus an additive map with central values that vanishes on
    commutators is a Lie derivation (the shape in Martindale's and
    Brešar's theorems). -/
theorem LieDerivation.add_central {d τ : A →+ A} (hd : Der d)
    (hc : ∀ x y : A, τ x * y = y * τ x) (hk : ∀ x y : A, τ (x * y - y * x) = 0) :
    LieDerivation (d + τ) := by
  intro x y
  have hlie := Der.subset_LDer hd x y
  have hx := hc x y
  have hy := hc y x
  rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
    hlie, hk x y, add_mul, mul_add, add_mul, mul_add, hx, hy]
  -- only the central terms y·τx and x·τy remain; they cancel in pairs
  abel_nf

/-- The central part of a Lie derivation `d + τ` is detected at the unit:
    if `τ 1 ≠ 0` then `d + τ` is not a derivation. -/
theorem not_Der_of_add_central {d τ : A →+ A} (hd : Der d) (h1 : τ 1 ≠ 0) :
    ¬ Der (d + τ) := by
  intro h
  have hsum := Der.map_one h
  rw [AddMonoidHom.add_apply, Der.map_one hd, zero_add] at hsum
  exact h1 hsum

/-! ## The identity braiding -/

/-- The identity braiding σ(x⊗y) = x⊗y, written as a binary map σ(x,y) = x. -/
def identityBraiding (x _y : A) : A := x

theorem symmetrizedProduct_id (x y : A) :
    symmetrizedProduct identityBraiding x y = x * y + x * y := rfl

/-- (Remark 2.4) When 2 is cancellable in A, the braided-symmetric
    derivations for the identity braiding are exactly the derivations. -/
theorem braidedSymmetricDerivation_id_iff_Der
    (h2 : ∀ a : A, a + a = 0 → a = 0) {D : A →+ A} :
    BraidedSymmetricDerivation identityBraiding D ↔ Der D := by
  constructor
  · intro h x y
    have hxy := h x y
    rw [symmetrizedProduct_id, symmetrizedProduct_id, symmetrizedProduct_id,
      map_add] at hxy
    -- hxy : D(xy) + D(xy) = (Dx y + Dx y) + (x Dy + x Dy)
    apply eq_of_sub_eq_zero
    apply h2
    rw [← sub_eq_zero.mpr hxy]
    abel
  · intro h x y
    rw [symmetrizedProduct_id, symmetrizedProduct_id, symmetrizedProduct_id,
      map_add, h x y]
    abel

/-- (Remark 2.4, characteristic two) When 2 = 0 in A, every additive map is a
    braided-symmetric derivation for the identity braiding. -/
theorem braidedSymmetricDerivation_id_of_two_eq_zero
    (h2 : ∀ a : A, a + a = 0) (D : A →+ A) :
    BraidedSymmetricDerivation identityBraiding D := by
  intro x y
  rw [symmetrizedProduct_id, symmetrizedProduct_id, symmetrizedProduct_id,
    h2 (x * y), h2 (D x * y), h2 (x * D y), map_zero, add_zero]

/-! ## Mathlib's derivations

Mathlib's `Derivation R A A` is the commutative-algebra case of `Der`; the
bridge below lets the paper's commutative results use Mathlib's API instead of
restating it. -/
section MathlibDerivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem der_of_mathlibDerivation (D : Derivation R A A) : Der (D : A →+ A) := by
  intro x y
  have h := D.leibniz (a := x) (b := y)
  rw [smul_eq_mul, smul_eq_mul] at h
  change (D : A → A) (x * y) = (D : A → A) x * y + x * (D : A → A) y
  rw [h]
  ring

end MathlibDerivation

#print axioms jordanDerivation_of_braidedSymmetricDerivation_std
#print axioms braidedSymmetricDerivation_id_iff_Der
#print axioms braidedSymmetricDerivation_id_of_two_eq_zero
#print axioms Der.subset_JDer
#print axioms der_of_mathlibDerivation

end BraidedSymDeriv
