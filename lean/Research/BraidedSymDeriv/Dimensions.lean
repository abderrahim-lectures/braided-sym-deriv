/-
# The two dimension counts of Remark 4.6, as finrank statements

`dim BSDer^α = 3` and `dim Der^α = 2` for the four-dimensional `F₃`-algebra of
Remark 4.6 (basis `1, t, v, w` with `t² = 0`, `v² = w² = wv = t`, `vw = 0`,
`α` fixing `1, t` and negating `v, w`).  `Remark46.lean` proves the remark's
finite facts over `Fin 3` coefficients (its kernel `decide`s need the concrete
`Fin` arithmetic); here the same coordinate formulas are used over `ZMod 3`,
whose field structure supports the linear algebra the finrank statements need.

The bases (computed by the review's exact solver, verified here by membership
and spanning, and re-verified by exhaustive enumeration of the `3^16` linear
maps -- of which `6561 = 3^8` commute with `α`, `9 = 3^2` are in `Der^α`,
`27 = 3^3` in `BSDer^α` and `27 = 3^3` in `JDer^α`, the last two with the same
span).  `Der^α` is spanned by

* `B₁ = (1 ↦ 0, t ↦ 2t, v ↦ v, w ↦ w)`,
* `B₂ = (1 ↦ 0, t ↦ t,  v ↦ w, w ↦ 2v + w)`;

`BSDer^α` is spanned by

* `T = (1 ↦ 0, t ↦ t, v ↦ w,  w ↦ 2w)`,
* `U₁ = (1 ↦ 0, t ↦ 0, v ↦ v + w, w ↦ 0)`,
* `U₂ = (1 ↦ 0, t ↦ 0, v ↦ 0,     w ↦ v + w)`.

The paper's own `D` (`D v = v + w`, all else `0`) is `U₁`: it lies in
`BSDer^α` and is a Jordan derivation, but not a derivation — so it is also the
witness that Corollary 3.5 needs semiprimeness (the algebra is not semiprime:
`t ≠ 0` and `t * (1) * t = t² = 0`).
-/
import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Remark46Dim

abbrev K := ZMod 3
abbrev A := Fin 4 → K

/-! ## The algebra -/

/-- The multiplication of Remark 4.6, in coordinates `(a₀, a₁, a₂, a₃)` of
`a₀ · 1 + a₁ · t + a₂ · v + a₃ · w` — the same table as `Remark46.lean`. -/
def mul (x y : A) : A := fun i =>
  match i with
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3 + x 3 * y 2
  | 2 => x 0 * y 2 + x 2 * y 0
  | 3 => x 0 * y 3 + x 3 * y 0

/-- The involution `α`: fixes `1, t`, negates `v, w`. -/
def alphaLin : A →ₗ[K] A where
  toFun x := fun i => match i with
    | 0 => x 0
    | 1 => x 1
    | 2 => -x 2
    | 3 => -x 3
  map_add' x y := by funext i; fin_cases i <;> simp [Pi.add_apply] <;> abel
  map_smul' a x := by funext i; fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul]

/-- The twisted product `x ·_σ y = xy + α(y)α(x)`. -/
def bsd (x y : A) : A := mul x y + mul (alphaLin y) (alphaLin x)

/-- The Jordan product `x ∘ y = xy + yx`. -/
def jordan (x y : A) : A := mul x y + mul y x

/-! ## Bilinearity -/

theorem mul_add (x y z : A) : mul (x + y) z = mul x z + mul y z := by
  funext k; fin_cases k <;> simp [mul, Pi.add_apply] <;> ring

theorem add_mul (x y z : A) : mul x (y + z) = mul x y + mul x z := by
  funext k; fin_cases k <;> simp [mul, Pi.add_apply] <;> ring

theorem mul_smul (c : K) (x y : A) : mul (c • x) y = c • mul x y := by
  funext k; fin_cases k <;> simp [mul, Pi.smul_apply, smul_eq_mul] <;> ring

theorem smul_mul (c : K) (x y : A) : mul x (c • y) = c • mul x y := by
  funext k; fin_cases k <;> simp [mul, Pi.smul_apply, smul_eq_mul] <;> ring

theorem bsd_add_l (x y z : A) : bsd (x + y) z = bsd x z + bsd y z := by
  simp only [bsd, mul_add, alphaLin.map_add, add_mul]
  abel

theorem bsd_add_r (x y z : A) : bsd x (y + z) = bsd x y + bsd x z := by
  simp only [bsd, add_mul, alphaLin.map_add, mul_add]
  abel

theorem bsd_smul_l (c : K) (x y : A) : bsd (c • x) y = c • bsd x y := by
  simp only [bsd, mul_smul, alphaLin.map_smul, smul_mul, smul_add]

theorem bsd_smul_r (c : K) (x y : A) : bsd x (c • y) = c • bsd x y := by
  simp only [bsd, smul_mul, alphaLin.map_smul, mul_smul, smul_add]

theorem jordan_add_l (x y z : A) : jordan (x + y) z = jordan x z + jordan y z := by
  simp only [jordan, mul_add, add_mul]
  abel

theorem jordan_add_r (x y z : A) : jordan x (y + z) = jordan x y + jordan x z := by
  simp only [jordan, add_mul, mul_add]
  abel

theorem jordan_smul_l (c : K) (x y : A) : jordan (c • x) y = c • jordan x y := by
  simp only [jordan, mul_smul, smul_mul, smul_add]

theorem jordan_smul_r (c : K) (x y : A) : jordan x (c • y) = c • jordan x y := by
  simp only [jordan, smul_mul, mul_smul, smul_add]

/-! ## The basis and the coordinate decomposition -/

/-- The basis vector `e i` (with `e 0 = 1`, `e 1 = t`, `e 2 = v`, `e 3 = w`). -/
def e (i : Fin 4) : A := fun k => if k = i then 1 else 0

theorem one_mul_vec (x : A) : mul (e 0) x = x := by
  funext k; fin_cases k <;> simp [mul, e]

theorem mul_one_vec (x : A) : mul x (e 0) = x := by
  funext k; fin_cases k <;> simp [mul, e]

theorem mul_zero_vec (x : A) : mul 0 x = 0 := by funext k; fin_cases k <;> simp [mul]

theorem zero_mul_vec (x : A) : mul x 0 = 0 := by funext k; fin_cases k <;> simp [mul]

/-- Every element is the sum of its coordinates times the basis. -/
theorem sum_eq (x : A) :
    x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 = x := by
  funext k
  fin_cases k <;> simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem alphaLin_e0 : alphaLin (e 0) = e 0 := by
  funext k; fin_cases k <;> simp [alphaLin, e]

theorem alphaLin_e1 : alphaLin (e 1) = e 1 := by
  funext k; fin_cases k <;> simp [alphaLin, e]

theorem alphaLin_e2 : alphaLin (e 2) = -(e 2) := by
  funext k; fin_cases k <;> simp [alphaLin, e]

theorem alphaLin_e3 : alphaLin (e 3) = -(e 3) := by
  funext k; fin_cases k <;> simp [alphaLin, e]

theorem alphaLin_apply_0 (x : A) : alphaLin x 0 = x 0 := rfl
theorem alphaLin_apply_1 (x : A) : alphaLin x 1 = x 1 := rfl
theorem alphaLin_apply_2 (x : A) : alphaLin x 2 = -x 2 := rfl
theorem alphaLin_apply_3 (x : A) : alphaLin x 3 = -x 3 := rfl

/-! ## The map space and the three classes -/

/-- `D` is a derivation commuting with `α` (the paper's `Der(A)^α`). -/
def Derα (D : A →ₗ[K] A) : Prop :=
  (∀ x y, D (mul x y) = mul (D x) y + mul x (D y)) ∧ ∀ x, D (alphaLin x) = alphaLin (D x)

/-- `D` is a braided-symmetric derivation for `σ_α`, commuting with `α`. -/
def BSDerα (D : A →ₗ[K] A) : Prop :=
  (∀ x y, D (bsd x y) = bsd (D x) y + bsd x (D y)) ∧ ∀ x, D (alphaLin x) = alphaLin (D x)

/-- `D` is a Jordan derivation commuting with `α`. -/
def JDerα (D : A →ₗ[K] A) : Prop :=
  (∀ x y, D (jordan x y) = jordan (D x) y + jordan x (D y)) ∧ ∀ x, D (alphaLin x) = alphaLin (D x)

/-- A linear map from an explicit table of rows: `(linMap c) x = fun k => Σ i, c i k * x i`,
so `c i` is the image of the `i`-th basis vector. -/
def linMap (c : Fin 4 → Fin 4 → K) : A →ₗ[K] A where
  toFun x := fun k => ∑ i, c i k * x i
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  map_smul' a x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [RingHom.id_apply]; ring

theorem linMap_apply (c : Fin 4 → Fin 4 → K) (x : A) (k : Fin 4) :
    linMap c x k = ∑ i, c i k * x i := rfl

theorem linMap_e (c : Fin 4 → Fin 4 → K) (i k : Fin 4) :
    linMap c (e i) k = c i k := by
  simp [linMap_apply, e, Finset.sum_ite_eq']

/-! ## The submodules of the three classes -/

theorem derα_zero : Derα 0 :=
  ⟨fun x y => by simp [mul_zero_vec, zero_mul_vec], fun x => by simp⟩

theorem derα_add {D E : A →ₗ[K] A} (hD : Derα D) (hE : Derα E) : Derα (D + E) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.add_apply]
    rw [hD.1, hE.1, mul_add, add_mul]
    abel
  · intro x
    simp only [LinearMap.add_apply]
    rw [hD.2, hE.2, map_add]

theorem derα_smul (c : K) {D : A →ₗ[K] A} (hD : Derα D) : Derα (c • D) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.smul_apply]
    rw [hD.1, smul_add, mul_smul, smul_mul]
  · intro x
    simp only [LinearMap.smul_apply]
    rw [hD.2, alphaLin.map_smul]

theorem bsderα_zero : BSDerα 0 :=
  ⟨fun x y => by simp [bsd, mul_zero_vec, zero_mul_vec], fun x => by simp⟩

theorem bsderα_add {D E : A →ₗ[K] A} (hD : BSDerα D) (hE : BSDerα E) : BSDerα (D + E) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.add_apply]
    rw [hD.1, hE.1, bsd_add_l, bsd_add_r]
    abel
  · intro x
    simp only [LinearMap.add_apply]
    rw [hD.2, hE.2, map_add]

theorem bsderα_smul (c : K) {D : A →ₗ[K] A} (hD : BSDerα D) : BSDerα (c • D) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.smul_apply]
    rw [hD.1, smul_add, bsd_smul_l, bsd_smul_r]
  · intro x
    simp only [LinearMap.smul_apply]
    rw [hD.2, alphaLin.map_smul]

theorem jderα_zero : JDerα 0 :=
  ⟨fun x y => by simp [jordan, mul_zero_vec, zero_mul_vec], fun x => by simp⟩

theorem jderα_add {D E : A →ₗ[K] A} (hD : JDerα D) (hE : JDerα E) : JDerα (D + E) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.add_apply]
    rw [hD.1, hE.1, jordan_add_l, jordan_add_r]
    abel
  · intro x
    simp only [LinearMap.add_apply]
    rw [hD.2, hE.2, map_add]

theorem jderα_smul (c : K) {D : A →ₗ[K] A} (hD : JDerα D) : JDerα (c • D) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.smul_apply]
    rw [hD.1, smul_add, jordan_smul_l, jordan_smul_r]
  · intro x
    simp only [LinearMap.smul_apply]
    rw [hD.2, alphaLin.map_smul]

def DerαSub : Submodule K (A →ₗ[K] A) where
  carrier := {D | Derα D}
  zero_mem' := derα_zero
  add_mem' hD hE := derα_add hD hE
  smul_mem' c _ hD := derα_smul c hD

def BSDerαSub : Submodule K (A →ₗ[K] A) where
  carrier := {D | BSDerα D}
  zero_mem' := bsderα_zero
  add_mem' hD hE := bsderα_add hD hE
  smul_mem' c _ hD := bsderα_smul c hD

def JDerαSub : Submodule K (A →ₗ[K] A) where
  carrier := {D | JDerα D}
  zero_mem' := jderα_zero
  add_mem' hD hE := jderα_add hD hE
  smul_mem' c _ hD := jderα_smul c hD

/-! ## The basis maps -/

/-- `Der^α` generator: `t ↦ 2t`, `v ↦ v`, `w ↦ w`. -/
def B₁ : A →ₗ[K] A :=
  linMap ![![0, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- `Der^α` generator: `t ↦ t`, `v ↦ w`, `w ↦ 2v + w`. -/
def B₂ : A →ₗ[K] A :=
  linMap ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 2, 1]]

/-- `BSDer^α` generator: `t ↦ t`, `v ↦ w`, `w ↦ 2w`. -/
def T : A →ₗ[K] A :=
  linMap ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 2]]

/-- `BSDer^α` generator: `v ↦ v + w` (the paper's `D`). -/
def U₁ : A →ₗ[K] A :=
  linMap ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 0]]

/-- `BSDer^α` generator: `w ↦ v + w`. -/
def U₂ : A →ₗ[K] A :=
  linMap ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 1]]

/-! ## Two bilinear extension lemmas -/

/-- Two bilinear maps that agree on the sixteen basis pairs agree everywhere. -/
theorem bilinear_eq_of_basis {G H : A → A → A}
    (hGa : ∀ a b c, G (a + b) c = G a c + G b c) (hGk : ∀ (k : K) a b, G (k • a) b = k • G a b)
    (hGr : ∀ a b c, G a (b + c) = G a b + G a c) (hGk2 : ∀ (k : K) a b, G a (k • b) = k • G a b)
    (hHa : ∀ a b c, H (a + b) c = H a c + H b c) (hHk : ∀ (k : K) a b, H (k • a) b = k • H a b)
    (hHr : ∀ a b c, H a (b + c) = H a b + H a c) (hHk2 : ∀ (k : K) a b, H a (k • b) = k • H a b)
    (hb : ∀ i j, G (e i) (e j) = H (e i) (e j)) : ∀ a b, G a b = H a b := by
  intro a b
  conv_lhs => rw [← sum_eq a, ← sum_eq b]
  conv_rhs => rw [← sum_eq a, ← sum_eq b]
  simp only [hGa, hGk, hGr, hGk2, hHa, hHk, hHr, hHk2, hb]

/-- A linear map satisfying the `P`-Leibniz rule on the sixteen basis pairs
satisfies it on all pairs, for any bilinear `P`. -/
theorem leibniz_of_basis {D : A →ₗ[K] A} {P : A → A → A}
    (hPl : ∀ a b c, P (a + b) c = P a c + P b c) (hPk : ∀ (k : K) a b, P (k • a) b = k • P a b)
    (hPr : ∀ a b c, P a (b + c) = P a b + P a c) (hPk2 : ∀ (k : K) a b, P a (k • b) = k • P a b)
    (h : ∀ i j, D (P (e i) (e j)) = P (D (e i)) (e j) + P (e i) (D (e j))) :
    ∀ x y, D (P x y) = P (D x) y + P x (D y) := by
  refine bilinear_eq_of_basis ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro a b c; simp only [map_add, hPl] <;> abel
  · intro k a b; simp only [map_smul, hPk] <;> abel
  · intro a b c; simp only [map_add, hPr] <;> abel
  · intro k a b; simp only [map_smul, hPk2] <;> abel
  · intro a b c; simp only [map_add, hPl] <;> abel
  · intro k a b; simp only [map_smul, hPk, smul_add]
  · intro a b c; simp only [map_add, hPr] <;> abel
  · intro k a b; simp only [map_smul, hPk2, smul_add]

/-- A linear map commuting with `α` on the basis commutes with it everywhere. -/
theorem comm_of_basis {D : A →ₗ[K] A}
    (h : ∀ i, D (alphaLin (e i)) = alphaLin (D (e i))) : ∀ x, D (alphaLin x) = alphaLin (D x) := by
  intro x
  conv_lhs => rw [← sum_eq x]
  conv_rhs => rw [← sum_eq x]
  simp only [map_add, map_smul, h]

/-- Two linear endomorphisms agreeing on the basis are equal. -/
theorem lin_eq_of_basis {F G : A →ₗ[K] A} (h : ∀ i, F (e i) = G (e i)) : F = G := by
  apply LinearMap.ext
  intro x
  conv_lhs => rw [← sum_eq x]
  conv_rhs => rw [← sum_eq x]
  simp only [map_add, map_smul, h]

/-! ## Membership of the generators -/

theorem B₁_der : Derα B₁ := by
  refine ⟨leibniz_of_basis mul_add mul_smul add_mul smul_mul (fun i j => ?_),
          comm_of_basis (fun i => ?_)⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> decide
  · fin_cases i <;> ext k <;> fin_cases k <;> decide

theorem B₂_der : Derα B₂ := by
  refine ⟨leibniz_of_basis mul_add mul_smul add_mul smul_mul (fun i j => ?_),
          comm_of_basis (fun i => ?_)⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> decide
  · fin_cases i <;> ext k <;> fin_cases k <;> decide

theorem T_bsder : BSDerα T := by
  refine ⟨leibniz_of_basis bsd_add_l bsd_smul_l bsd_add_r bsd_smul_r (fun i j => ?_),
          comm_of_basis (fun i => ?_)⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> decide
  · fin_cases i <;> ext k <;> fin_cases k <;> decide

theorem U₁_bsder : BSDerα U₁ := by
  refine ⟨leibniz_of_basis bsd_add_l bsd_smul_l bsd_add_r bsd_smul_r (fun i j => ?_),
          comm_of_basis (fun i => ?_)⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> decide
  · fin_cases i <;> ext k <;> fin_cases k <;> decide

theorem U₂_bsder : BSDerα U₂ := by
  refine ⟨leibniz_of_basis bsd_add_l bsd_smul_l bsd_add_r bsd_smul_r (fun i j => ?_),
          comm_of_basis (fun i => ?_)⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> decide
  · fin_cases i <;> ext k <;> fin_cases k <;> decide

/-! ## Spanning: the two dimension counts -/

/-! ## Closed products on the needed basis pairs -/

private lemma mul_e00 : mul (e 0) (e 0) = e 0 := one_mul_vec (e 0)
private lemma mul_e12 : mul (e 1) (e 2) = 0 := by funext k; fin_cases k <;> decide
private lemma mul_e22 : mul (e 2) (e 2) = e 1 := by funext k; fin_cases k <;> decide
private lemma mul_e23 : mul (e 2) (e 3) = 0 := by funext k; fin_cases k <;> decide
private lemma mul_e32 : mul (e 3) (e 2) = e 1 := by funext k; fin_cases k <;> decide

private lemma neg_eq_two_mul (x : K) : -x = 2 * x := by
  have h2 : (2 : K) = -1 := by decide
  rw [h2, neg_one_mul]

/-- In `ZMod 3`, `x = -x` forces `x = 0`. -/
private lemma eq_zero_of_eq_neg (x : K) (h : x = -x) : x = 0 := by
  have h2 : x + x = 0 := by nth_rewrite 2 [h]; exact add_neg_cancel x
  have h3 : (2 : K) * x = 0 := by rw [two_mul]; exact h2
  exact (mul_eq_zero.mp h3).resolve_left (by decide)

/-! ## Row values of the generators -/

theorem B₁_e0 : B₁ (e 0) = 0 := by funext k; fin_cases k <;> decide
theorem B₁_e1 : B₁ (e 1) = 2 • e 1 := by funext k; fin_cases k <;> decide
theorem B₁_e2 : B₁ (e 2) = e 2 := by funext k; fin_cases k <;> decide
theorem B₁_e3 : B₁ (e 3) = e 3 := by funext k; fin_cases k <;> decide
theorem B₂_e0 : B₂ (e 0) = 0 := by funext k; fin_cases k <;> decide
theorem B₂_e1 : B₂ (e 1) = e 1 := by funext k; fin_cases k <;> decide
theorem B₂_e2 : B₂ (e 2) = e 3 := by funext k; fin_cases k <;> decide
theorem B₂_e3 : B₂ (e 3) = 2 • e 2 + e 3 := by funext k; fin_cases k <;> decide

/-! ## The combination, evaluated on the basis -/

theorem comb_e0 (a b : K) : (a • B₁ + b • B₂) (e 0) = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, B₁_e0, B₂_e0]
  rfl

theorem comb_e1 (a b : K) : (a • B₁ + b • B₂) (e 1) = (2 * a + b) • e 1 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, B₁_e1, B₂_e1]
  funext k
  fin_cases k <;> simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem comb_e2 (a b : K) : (a • B₁ + b • B₂) (e 2) = a • e 2 + b • e 3 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, B₁_e2, B₂_e2]

theorem comb_e3 (a b : K) : (a • B₁ + b • B₂) (e 3) = b • (2 • e 2) + (a + b) • e 3 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, B₁_e3, B₂_e3, smul_add]
  funext k
  fin_cases k <;> simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem comb_e1_0 (a b : K) : (a • B₁ + b • B₂) (e 1) 0 = 0 := by
  rw [comb_e1]; simp [e, Pi.smul_apply, smul_eq_mul]

theorem comb_e1_1 (a b : K) : (a • B₁ + b • B₂) (e 1) 1 = 2 * a + b := by
  rw [comb_e1]; simp [e, Pi.smul_apply, smul_eq_mul]; try ring

theorem comb_e1_2 (a b : K) : (a • B₁ + b • B₂) (e 1) 2 = 0 := by
  rw [comb_e1]; simp [e, Pi.smul_apply, smul_eq_mul]

theorem comb_e1_3 (a b : K) : (a • B₁ + b • B₂) (e 1) 3 = 0 := by
  rw [comb_e1]; simp [e, Pi.smul_apply, smul_eq_mul]

theorem comb_e2_2 (a b : K) : (a • B₁ + b • B₂) (e 2) 2 = a := by
  rw [comb_e2]; simp [e, Pi.smul_apply, smul_eq_mul] <;> ring

theorem comb_e2_3 (a b : K) : (a • B₁ + b • B₂) (e 2) 3 = b := by
  rw [comb_e2]; simp [e, Pi.smul_apply, smul_eq_mul] <;> ring

theorem comb_e3_2 (a b : K) : (a • B₁ + b • B₂) (e 3) 2 = 2 * b := by
  rw [comb_e3]; simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem comb_e3_3 (a b : K) : (a • B₁ + b • B₂) (e 3) 3 = a + b := by
  rw [comb_e3]; simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-! ## Spanning: `Der^α` is exactly `span {B₁, B₂}` -/

/-- `Der^α` is exactly `span {B₁, B₂}`. -/
theorem derα_eq_span :
    (DerαSub : Set (A →ₗ[K] A)) = (Submodule.span K ({B₁, B₂} : Set (A →ₗ[K] A)) : Set _) := by
  refine Set.Subset.antisymm (fun D hD => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨hleib, hcomm⟩ := hD
    -- The unit: `D 1 = 0`.
    have hD0 : D (e 0) = 0 := by
      have h1 : D (e 0) = D (e 0) + D (e 0) := by
        simpa [mul_e00, one_mul_vec, mul_one_vec] using hleib (e 0) (e 0)
      funext k
      simp only [Pi.zero_apply]
      have h1k : (D (e 0)) k = (D (e 0)) k + (D (e 0)) k := by simpa using congrFun h1 k
      exact (add_left_cancel (show (D (e 0)) k + 0 = (D (e 0)) k + (D (e 0)) k by
        simpa using h1k)).symm
    have hα1 : alphaLin (e 1) = e 1 := alphaLin_e1
    have hα2 : alphaLin (e 2) = -(e 2) := alphaLin_e2
    have hα3 : alphaLin (e 3) = -(e 3) := alphaLin_e3
    -- `D t` has zero `1`, `v`, `w` coordinates.
    have c0 : (D (e 1)) 0 = 0 := by
      have h := hleib (e 1) (e 2)
      rw [mul_e12, map_zero] at h
      have h2 := congrFun h 2
      simp (config := { decide := true }) only [mul, e, Pi.add_apply, Pi.zero_apply,
        ite_true, ite_false] at h2
      simp at h2
      exact h2.symm
    have c2 : (D (e 1)) 2 = 0 := by
      have h := hcomm (e 1)
      rw [hα1] at h
      have h2 := congrFun h 2
      simp only [alphaLin_apply_2] at h2
      exact eq_zero_of_eq_neg _ h2
    have c3 : (D (e 1)) 3 = 0 := by
      have h := hcomm (e 1)
      rw [hα1] at h
      have h3 := congrFun h 3
      simp only [alphaLin_apply_3] at h3
      exact eq_zero_of_eq_neg _ h3
    -- `D v` and `D w` have zero `1`, `t` coordinates.
    have v0 : (D (e 2)) 0 = 0 := by
      have h := hcomm (e 2)
      rw [hα2, map_neg] at h
      have h2 := congrFun h 0
      simp only [Pi.neg_apply, alphaLin_apply_0] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    have v1 : (D (e 2)) 1 = 0 := by
      have h := hcomm (e 2)
      rw [hα2, map_neg] at h
      have h2 := congrFun h 1
      simp only [Pi.neg_apply, alphaLin_apply_1] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    have w0 : (D (e 3)) 0 = 0 := by
      have h := hcomm (e 3)
      rw [hα3, map_neg] at h
      have h2 := congrFun h 0
      simp only [Pi.neg_apply, alphaLin_apply_0] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    have w1 : (D (e 3)) 1 = 0 := by
      have h := hcomm (e 3)
      rw [hα3, map_neg] at h
      have h2 := congrFun h 1
      simp only [Pi.neg_apply, alphaLin_apply_1] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    -- The three linear relations on the remaining coordinates.
    have E1 : (D (e 1)) 1 = 2 * (D (e 2)) 2 + (D (e 2)) 3 := by
      have h := hleib (e 2) (e 2)
      rw [mul_e22] at h
      have h2 := congrFun h 1
      simp (config := { decide := true }) only [mul, e, Pi.add_apply, ite_true, ite_false] at h2
      simp at h2
      linear_combination h2
    have E2 : (D (e 3)) 2 = -(D (e 2)) 3 := by
      have h := hleib (e 2) (e 3)
      rw [mul_e23, map_zero] at h
      have h2 := congrFun h 1
      simp (config := { decide := true }) only [mul, e, Pi.add_apply, Pi.zero_apply,
        ite_true, ite_false] at h2
      simp at h2
      linear_combination (-1) * h2
    have E3 : (D (e 3)) 3 = (D (e 2)) 2 + (D (e 2)) 3 := by
      have h := hleib (e 3) (e 2)
      rw [mul_e32] at h
      have h2 := congrFun h 1
      simp (config := { decide := true }) only [mul, e, Pi.add_apply, ite_true, ite_false] at h2
      simp at h2
      rw [E1, E2] at h2
      linear_combination (-1) * h2
    -- The combination: coefficients read off `D v`.
    have hb0 : D (e 0) = ((D (e 2)) 2 • B₁ + (D (e 2)) 3 • B₂) (e 0) := by
      rw [hD0, comb_e0]
    have hb1 : D (e 1) = ((D (e 2)) 2 • B₁ + (D (e 2)) 3 • B₂) (e 1) := by
      rw [comb_e1]
      funext k
      fin_cases k
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; exact c0
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
        try rw [E1]; try ring
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; exact c2
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; exact c3
    have hb2 : D (e 2) = ((D (e 2)) 2 • B₁ + (D (e 2)) 3 • B₂) (e 2) := by
      rw [comb_e2]
      funext k
      fin_cases k
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; exact v0
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; exact v1
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; try ring
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; try ring
    have hb3 : D (e 3) = ((D (e 2)) 2 • B₁ + (D (e 2)) 3 • B₂) (e 3) := by
      rw [comb_e3]
      funext k
      fin_cases k
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; exact w0
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]; exact w1
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
        try rw [E2, neg_eq_two_mul]; try ring
      · simp (config := { decide := true }) only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.reduceFinMk, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
        try rw [E3]; try ring
    have hcomb : D = (D (e 2)) 2 • B₁ + (D (e 2)) 3 • B₂ :=
      lin_eq_of_basis (fun i => by
        fin_cases i
        · simpa using hb0
        · simpa using hb1
        · simpa using hb2
        · simpa using hb3)
    rw [hcomb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro D hD
    rcases hD with rfl | rfl
    · exact B₁_der
    · exact B₂_der

/-! ## The two dimension counts -/

theorem linIndep_B : LinearIndependent K ![B₁, B₂] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  have h2 : (a • B₁ + b • B₂) (e 2) = 0 := by rw [h]; rfl
  simp only [LinearMap.add_apply, LinearMap.smul_apply, B₁_e2, B₂_e2] at h2
  constructor
  · have hc := congrFun h2 2
    simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
    simpa using hc
  · have hc := congrFun h2 3
    simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
    simpa using hc

/-- `dim Der^α = 2` for the algebra of Remark 4.6. -/
theorem finrank_derα : Module.finrank K DerαSub = 2 := by
  have h : DerαSub = Submodule.span K ({B₁, B₂} : Set (A →ₗ[K] A)) :=
    SetLike.coe_injective derα_eq_span
  rw [h]
  have hset : ({B₁, B₂} : Set (A →ₗ[K] A)) = Set.range ![B₁, B₂] := by
    ext D
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
  rw [hset, finrank_span_eq_card linIndep_B]
  simp only [Fintype.card_fin]

/-! ## The `BSDer^α` span: `dim BSDer^α = 3` -/

/-- The twisted product in coordinates: `x ·_σ y` has no `v`- or `w`-component, and
its two remaining coordinates are as displayed. -/
theorem bsd_apply (x y : A) :
    bsd x y =
      (2 * (x 0 * y 0)) • e 0 +
        (2 * (x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3) + x 3 * y 2 + x 2 * y 3) • e 1 := by
  funext k
  fin_cases k <;>
    simp [bsd, mul, alphaLin, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem bsd_apply_0 (x y : A) : bsd x y 0 = 2 * (x 0 * y 0) := by
  rw [bsd_apply]; simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem bsd_apply_1 (x y : A) :
    bsd x y 1 = 2 * (x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3) + x 3 * y 2 + x 2 * y 3 := by
  rw [bsd_apply]; simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem bsd_apply_2 (x y : A) : bsd x y 2 = 0 := by
  rw [bsd_apply]; simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem bsd_apply_3 (x y : A) : bsd x y 3 = 0 := by
  rw [bsd_apply]; simp [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- The `k`-coordinate of the twisted Leibniz rule, with the values of `D` on the
basis left abstract. -/
theorem bsder_coord {D : A →ₗ[K] A} (hleib : ∀ x y, D (bsd x y) = bsd (D x) y + bsd x (D y))
    (x y : A) (k : Fin 4) :
    (2 * (x 0 * y 0)) * (D (e 0)) k +
        (2 * (x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3) + x 3 * y 2 + x 2 * y 3) *
          (D (e 1)) k =
      bsd (D x) y k + bsd x (D y) k := by
  have h := congrFun (hleib x y) k
  rw [show bsd x y = (2 * (x 0 * y 0)) • e 0 +
        (2 * (x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3) + x 3 * y 2 + x 2 * y 3) • e 1
      from bsd_apply x y,
    map_add, map_smul, map_smul] at h
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h

/-- In `ZMod 3`, `3x = 0`. -/
private lemma three_mul (x : K) : 3 * x = 0 := by
  have h3 : (3 : K) = 0 := by decide
  rw [h3, zero_mul]

/-- In `ZMod 3`, a leading factor `2` can be cancelled. -/
private lemma two_mul_inj {x y : K} (h : 2 * x = 2 * y) : x = y := by
  have h4 : (2 : K) * 2 = 1 := by decide
  calc x = (2 * 2) * x := by rw [h4, one_mul]
    _ = 2 * (2 * x) := by ring
    _ = 2 * (2 * y) := by rw [h]
    _ = (2 * 2) * y := by ring
    _ = y := by rw [h4, one_mul]

/-! ## Row values of the generators -/

theorem T_e0 : T (e 0) = 0 := by funext k; fin_cases k <;> decide
theorem T_e1 : T (e 1) = e 1 := by funext k; fin_cases k <;> decide
theorem T_e2 : T (e 2) = e 3 := by funext k; fin_cases k <;> decide
theorem T_e3 : T (e 3) = (2 : K) • e 3 := by funext k; fin_cases k <;> decide
theorem U₁_e0 : U₁ (e 0) = 0 := by funext k; fin_cases k <;> decide
theorem U₁_e1 : U₁ (e 1) = 0 := by funext k; fin_cases k <;> decide
theorem U₁_e2 : U₁ (e 2) = e 2 + e 3 := by funext k; fin_cases k <;> decide
theorem U₁_e3 : U₁ (e 3) = 0 := by funext k; fin_cases k <;> decide
theorem U₂_e0 : U₂ (e 0) = 0 := by funext k; fin_cases k <;> decide
theorem U₂_e1 : U₂ (e 1) = 0 := by funext k; fin_cases k <;> decide
theorem U₂_e2 : U₂ (e 2) = 0 := by funext k; fin_cases k <;> decide
theorem U₂_e3 : U₂ (e 3) = e 2 + e 3 := by funext k; fin_cases k <;> decide

/-! ## The combination, evaluated on the basis -/

theorem comb3_e0 (a b c : K) : (a • T + b • U₁ + c • U₂) (e 0) = 0 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, T_e0, U₁_e0, U₂_e0, smul_zero]
  abel

theorem comb3_e1 (a b c : K) : (a • T + b • U₁ + c • U₂) (e 1) = a • e 1 := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, T_e1, U₁_e1, U₂_e1, smul_zero]
  abel

theorem comb3_e2 (a b c : K) : (a • T + b • U₁ + c • U₂) (e 2) = a • e 3 + b • (e 2 + e 3) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, T_e2, U₁_e2, U₂_e2, smul_zero]
  abel

theorem comb3_e3 (a b c : K) :
    (a • T + b • U₁ + c • U₂) (e 3) = a • ((2 : K) • e 3) + c • (e 2 + e 3) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, T_e3, U₁_e3, U₂_e3, smul_zero,
    smul_add]
  abel

/-! ## Spanning: `BSDer^α` is exactly `span {T, U₁, U₂}` -/

/-- `BSDer^α` is exactly `span {T, U₁, U₂}`. -/
theorem bsderα_eq_span :
    (BSDerαSub : Set (A →ₗ[K] A)) =
      (Submodule.span K ({T, U₁, U₂} : Set (A →ₗ[K] A)) : Set _) := by
  refine Set.Subset.antisymm (fun D hD => ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨hleib, hcomm⟩ := hD
    -- α-commutation splits `D` into its parts on `span {1, t}` and on `span {v, w}`
    have d2 : (D (e 0)) 2 = 0 := by
      have h := hcomm (e 0)
      rw [alphaLin_e0] at h
      have h2 := congrFun h 2
      simp only [alphaLin_apply_2] at h2
      exact eq_zero_of_eq_neg _ h2
    have d3 : (D (e 0)) 3 = 0 := by
      have h := hcomm (e 0)
      rw [alphaLin_e0] at h
      have h3 := congrFun h 3
      simp only [alphaLin_apply_3] at h3
      exact eq_zero_of_eq_neg _ h3
    have c2 : (D (e 1)) 2 = 0 := by
      have h := hcomm (e 1)
      rw [alphaLin_e1] at h
      have h2 := congrFun h 2
      simp only [alphaLin_apply_2] at h2
      exact eq_zero_of_eq_neg _ h2
    have c3 : (D (e 1)) 3 = 0 := by
      have h := hcomm (e 1)
      rw [alphaLin_e1] at h
      have h3 := congrFun h 3
      simp only [alphaLin_apply_3] at h3
      exact eq_zero_of_eq_neg _ h3
    have v0 : (D (e 2)) 0 = 0 := by
      have h := hcomm (e 2)
      rw [alphaLin_e2, map_neg] at h
      have h2 := congrFun h 0
      simp only [Pi.neg_apply, alphaLin_apply_0] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    have v1 : (D (e 2)) 1 = 0 := by
      have h := hcomm (e 2)
      rw [alphaLin_e2, map_neg] at h
      have h2 := congrFun h 1
      simp only [Pi.neg_apply, alphaLin_apply_1] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    have w0 : (D (e 3)) 0 = 0 := by
      have h := hcomm (e 3)
      rw [alphaLin_e3, map_neg] at h
      have h2 := congrFun h 0
      simp only [Pi.neg_apply, alphaLin_apply_0] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    have w1 : (D (e 3)) 1 = 0 := by
      have h := hcomm (e 3)
      rw [alphaLin_e3, map_neg] at h
      have h2 := congrFun h 1
      simp only [Pi.neg_apply, alphaLin_apply_1] at h2
      exact eq_zero_of_eq_neg _ h2.symm
    -- the rule at `(v, v)` kills `D 1`
    have c0 : (D (e 1)) 0 = 0 := by
      have h := bsder_coord hleib (e 2) (e 2) 0
      rw [bsd_apply_0, bsd_apply_0] at h
      norm_num [e] at h
      rcases h with h | h
      · exact absurd h (by decide)
      · exact h
    have d0 : (D (e 0)) 0 = 0 := by
      have h := bsder_coord hleib (e 0) (e 0) 0
      rw [bsd_apply_0, bsd_apply_0] at h
      norm_num [e] at h
      rcases h with h | h
      · exact absurd h (by decide)
      · exact h
    have d1 : (D (e 0)) 1 = 0 := by
      have h := bsder_coord hleib (e 0) (e 0) 1
      rw [bsd_apply_1, bsd_apply_1] at h
      norm_num [e] at h
      rcases h with h | h
      · exact absurd h (by decide)
      · exact h
    have hD0 : D (e 0) = 0 := by
      funext k
      fin_cases k
      exacts [d0, d1, d2, d3]
    -- the `t`-coordinate relations from `(v, v)` and `(w, w)`
    have hrel : (D (e 1)) 1 = 2 * (D (e 2)) 2 + (D (e 2)) 3 := by
      have h := bsder_coord hleib (e 2) (e 2) 1
      rw [bsd_apply_1, bsd_apply_1] at h
      simp [e] at h
      exact two_mul_inj (by linear_combination h)
    have hb : (D (e 2)) 3 = (D (e 1)) 1 + (D (e 2)) 2 := by
      rw [hrel]
      linear_combination (-1) * three_mul ((D (e 2)) 2)
    have hrel' : (D (e 1)) 1 = 2 * (D (e 3)) 3 + (D (e 3)) 2 := by
      have h := bsder_coord hleib (e 3) (e 3) 1
      rw [bsd_apply_1, bsd_apply_1] at h
      simp [e] at h
      exact two_mul_inj (by linear_combination h)
    have he : (D (e 3)) 3 = 2 * (D (e 1)) 1 + (D (e 3)) 2 := by
      rw [hrel']
      linear_combination (-1) * three_mul ((D (e 3)) 3) - three_mul ((D (e 3)) 2)
    -- the combination
    have hb0 : D (e 0) = ((D (e 1)) 1 • T + (D (e 2)) 2 • U₁ + (D (e 3)) 2 • U₂) (e 0) := by
      rw [hD0, comb3_e0]
    have hb1 : D (e 1) = ((D (e 1)) 1 • T + (D (e 2)) 2 • U₁ + (D (e 3)) 2 • U₂) (e 1) := by
      rw [comb3_e1]
      funext k
      fin_cases k
      · simpa [e] using c0
      · simp [e]
      · simpa [e] using c2
      · simpa [e] using c3
    have hb2 : D (e 2) = ((D (e 1)) 1 • T + (D (e 2)) 2 • U₁ + (D (e 3)) 2 • U₂) (e 2) := by
      rw [comb3_e2]
      funext k
      fin_cases k
      · simpa [e] using v0
      · simpa [e] using v1
      · simp [e]
      · simpa [e] using hb
    have hb3 : D (e 3) = ((D (e 1)) 1 • T + (D (e 2)) 2 • U₁ + (D (e 3)) 2 • U₂) (e 3) := by
      rw [comb3_e3]
      funext k
      fin_cases k
      · simpa [e] using w0
      · simpa [e] using w1
      · simp [e]
      · simpa [e, mul_comm] using he
    have hcomb : D = (D (e 1)) 1 • T + (D (e 2)) 2 • U₁ + (D (e 3)) 2 • U₂ :=
      lin_eq_of_basis (fun i => by
        fin_cases i
        · simpa using hb0
        · simpa using hb1
        · simpa using hb2
        · simpa using hb3)
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro D (rfl | rfl | rfl)
    · exact T_bsder
    · exact U₁_bsder
    · exact U₂_bsder

/-! ## Independence and the dimension count -/

theorem linIndep_bsder : LinearIndependent K ![T, U₁, U₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 = 0 := by
    have h := congrArg (fun (D : A →ₗ[K] A) => D (e 1) 1) hg
    simp [Fin.sum_univ_three, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      T_e1, U₁_e1, U₂_e1, e] at h
    simpa using h
  have h1 : g 1 = 0 := by
    have h := congrArg (fun (D : A →ₗ[K] A) => D (e 2) 2) hg
    simp [Fin.sum_univ_three, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      T_e2, U₁_e2, U₂_e2, e, Pi.add_apply] at h
    simpa using h
  have h2 : g 2 = 0 := by
    have h := congrArg (fun (D : A →ₗ[K] A) => D (e 3) 2) hg
    simp [Fin.sum_univ_three, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
      T_e3, U₁_e3, U₂_e3, e, Pi.add_apply] at h
    simpa using h
  intro i
  fin_cases i
  exacts [h0, h1, h2]

/-- `dim BSDer^α = 3` for the algebra of Remark 4.6. -/
theorem finrank_bsderα : Module.finrank K BSDerαSub = 3 := by
  have h : BSDerαSub = Submodule.span K ({T, U₁, U₂} : Set (A →ₗ[K] A)) :=
    SetLike.coe_injective bsderα_eq_span
  rw [h]
  have hset : ({T, U₁, U₂} : Set (A →ₗ[K] A)) = Set.range ![T, U₁, U₂] := by
    ext D
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  rw [hset, finrank_span_eq_card linIndep_bsder]
  simp only [Fintype.card_fin]

/-! ## The witness `U₁`

`U₁` is the paper's `D`: it is a braided-symmetric derivation and a Jordan
derivation but not a derivation — the counterexample to `BSDer = Der` (and the
proof that Corollary 3.5 needs semiprimeness, the algebra being non-semiprime:
`t * 1 * t = t² = 0` with `t ≠ 0`). -/

theorem U₁_jder : JDerα U₁ := by
  refine ⟨leibniz_of_basis jordan_add_l jordan_smul_l jordan_add_r jordan_smul_r (fun i j => ?_),
    comm_of_basis (fun i => ?_)⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> decide
  · fin_cases i <;> ext k <;> fin_cases k <;> decide

/-- `U₁` is not a derivation: at `(v, w)` the left side is `0` while the right
side is `t · t = t ≠ 0`. -/
theorem U₁_not_der : ¬ Derα U₁ := by
  intro h
  have h1 := congrFun (h.1 (e 2) (e 3)) 1
  rw [mul_e23, map_zero] at h1
  simp [mul, U₁_e2, U₁_e3, e, Pi.add_apply] at h1

end Remark46Dim
