import Mathlib

/-!
# `dim_ℝ Der(ℍ) = 3`

Remark 4.6 of [Adrabi2026, v85] states `dim BSDer_{σ_α}(ℍ)^α = 1` and
`dim BSDer_{σ_α}(ℍ) = 1 < 3 = dim Der(ℍ)` for a conjugation by a pure imaginary
quaternion. `QuaternionConj.class_is_line` proves the first statement. This
module proves the second: a derivation of `ℍ` is determined by three real
parameters, and the inner derivations by `i`, `j`, `k` are three independent
ones, so the space of derivations has dimension three.

No `sorry`, no `native_decide`.
-/

namespace QuaternionDim

open Quaternion

abbrev H := Quaternion ℝ

def i0 : H := ⟨0, 1, 0, 0⟩
def j0 : H := ⟨0, 0, 1, 0⟩
def k0 : H := ⟨0, 0, 0, 1⟩

@[simp] theorem i0_re : i0.re = 0 := rfl
@[simp] theorem i0_imI : i0.imI = 1 := rfl
@[simp] theorem i0_imJ : i0.imJ = 0 := rfl
@[simp] theorem i0_imK : i0.imK = 0 := rfl
@[simp] theorem j0_re : j0.re = 0 := rfl
@[simp] theorem j0_imI : j0.imI = 0 := rfl
@[simp] theorem j0_imJ : j0.imJ = 1 := rfl
@[simp] theorem j0_imK : j0.imK = 0 := rfl
@[simp] theorem k0_re : k0.re = 0 := rfl
@[simp] theorem k0_imI : k0.imI = 0 := rfl
@[simp] theorem k0_imJ : k0.imJ = 0 := rfl
@[simp] theorem k0_imK : k0.imK = 1 := rfl

@[simp] theorem i0_mul_i0 : i0 * i0 = -1 := by ext <;> simp [i0]
@[simp] theorem j0_mul_j0 : j0 * j0 = -1 := by ext <;> simp [j0]
@[simp] theorem k0_mul_k0 : k0 * k0 = -1 := by ext <;> simp [k0]
@[simp] theorem i0_mul_j0 : i0 * j0 = k0 := by ext <;> simp [i0, j0, k0]
@[simp] theorem j0_mul_i0 : j0 * i0 = -k0 := by ext <;> simp [i0, j0, k0]
@[simp] theorem i0_mul_k0 : i0 * k0 = -j0 := by ext <;> simp [i0, j0, k0]
@[simp] theorem k0_mul_i0 : k0 * i0 = j0 := by ext <;> simp [i0, j0, k0]
@[simp] theorem j0_mul_k0 : j0 * k0 = i0 := by ext <;> simp [i0, j0, k0]
@[simp] theorem k0_mul_j0 : k0 * j0 = -i0 := by ext <;> simp [i0, j0, k0]

/-- A derivation kills the unit. -/
theorem deriv_one (D : H →ₗ[ℝ] H) (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    D 1 = 0 := by
  have h := hD 1 1
  simp only [one_mul, mul_one] at h
  exact left_eq_add.mp h

/-- A derivation sends `x` with `x * x = -1` to an element anticommuting with `x`. -/
theorem deriv_anticomm (D : H →ₗ[ℝ] H) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    {x : H} (hx : x * x = -1) : D x * x + x * D x = 0 := by
  have h := hD x x
  rw [hx] at h
  have hm : D (-1 : H) = 0 := by
    have h1 : D (1 : H) = 0 := deriv_one D hD
    rw [show (-1 : H) = (-1 : ℝ) • (1 : H) by simp, map_smul, h1, smul_zero]
  rw [hm] at h
  exact h.symm

/-- The real and `i`-components of `D i` vanish. -/
theorem im_i_components (D : H →ₗ[ℝ] H) (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    (D i0).re = 0 ∧ (D i0).imI = 0 := by
  have h := deriv_anticomm D hD (x := i0) i0_mul_i0
  constructor
  · have h' := congrArg (fun q : H => q.imI) h
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h'
    dsimp only [i0] at h' ⊢
    linarith
  · have h' := congrArg (fun q : H => q.re) h
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h'
    dsimp only [i0] at h' ⊢
    linarith

/-- The real and `j`-components of `D j` vanish. -/
theorem im_j_components (D : H →ₗ[ℝ] H) (hD : ∀ x y, D (x * y) = D x * y + x * D y) :
    (D j0).re = 0 ∧ (D j0).imJ = 0 := by
  have h := deriv_anticomm D hD (x := j0) j0_mul_j0
  constructor
  · have h' := congrArg (fun q : H => q.imJ) h
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h'
    dsimp only [j0] at h' ⊢
    linarith
  · have h' := congrArg (fun q : H => q.re) h
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h'
    dsimp only [j0] at h' ⊢
    linarith

/-- The space of derivations of `ℍ`. -/
def DerSub : Submodule ℝ (H →ₗ[ℝ] H) where
  carrier := {D | ∀ x y : H, D (x * y) = D x * y + x * D y}
  zero_mem' := by
    intro x y
    simp only [LinearMap.zero_apply, zero_mul, mul_zero, add_zero]
  add_mem' := by
    intro D E hD hE x y
    simp only [LinearMap.add_apply, hD x y, hE x y, add_mul, mul_add]
    abel
  smul_mem' := by
    intro c D hD x y
    simp only [LinearMap.smul_apply, hD x y, smul_add, mul_smul_comm, smul_mul_assoc]

/-- The form of `D i` forced by anticommutation with `i`. -/
theorem Di_form (D : DerSub) :
    (D : H →ₗ[ℝ] H) i0 = ((D : H →ₗ[ℝ] H) i0).imJ • j0
      + ((D : H →ₗ[ℝ] H) i0).imK • k0 := by
  have h := im_i_components (D : H →ₗ[ℝ] H) D.2
  dsimp only [i0] at h
  ext <;> simp [i0, j0, k0, h.1, h.2]

/-- The form of `D j` forced by anticommutation with `j`. -/
theorem Dj_form (D : DerSub) :
    (D : H →ₗ[ℝ] H) j0 = ((D : H →ₗ[ℝ] H) j0).imI • i0
      + ((D : H →ₗ[ℝ] H) j0).imK • k0 := by
  have h := im_j_components (D : H →ₗ[ℝ] H) D.2
  dsimp only [j0] at h
  ext <;> simp [i0, j0, k0, h.1, h.2]

/-- The `i`-component of `D j` is minus the `j`-component of `D i`. -/
theorem Dj_imI_eq (D : DerSub) :
    ((D : H →ₗ[ℝ] H) j0).imI = -((D : H →ₗ[ℝ] H) i0).imJ := by
  have h := D.2 i0 j0
  rw [i0_mul_j0] at h
  have hk := deriv_anticomm (D : H →ₗ[ℝ] H) D.2 (x := k0) k0_mul_k0
  have h' := congrArg (fun q : H => q.re) h
  have hk' := congrArg (fun q : H => q.imK) hk
  simp [Di_form D, Dj_form D, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, i0, j0, k0] at h' hk'
  dsimp only [i0, j0, k0] at h' hk' ⊢
  linarith

/-- The three parameters of a derivation. -/
noncomputable def params (D : DerSub) : ℝ × ℝ × ℝ :=
  (((D : H →ₗ[ℝ] H) i0).imJ, ((D : H →ₗ[ℝ] H) i0).imK, ((D : H →ₗ[ℝ] H) j0).imK)

/-- The parameter map is linear. -/
noncomputable def paramsLin : DerSub →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun := params
  map_add' := by
    intro D E
    ext <;> simp [params, LinearMap.add_apply]
  map_smul' := by
    intro c D
    ext <;> simp [params, LinearMap.smul_apply]

/-- The parameter map is injective: a derivation is determined by its three
parameters. -/
theorem params_injective : Function.Injective paramsLin := by
  intro D E h
  have h1 : ((D : H →ₗ[ℝ] H) i0).imJ = ((E : H →ₗ[ℝ] H) i0).imJ :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have h2 : ((D : H →ₗ[ℝ] H) i0).imK = ((E : H →ₗ[ℝ] H) i0).imK :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 : ((D : H →ₗ[ℝ] H) j0).imK = ((E : H →ₗ[ℝ] H) j0).imK :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hDi : (D : H →ₗ[ℝ] H) i0 = (E : H →ₗ[ℝ] H) i0 := by
    rw [Di_form D, Di_form E, h1, h2]
  have hDj : (D : H →ₗ[ℝ] H) j0 = (E : H →ₗ[ℝ] H) j0 := by
    rw [Dj_form D, Dj_form E, Dj_imI_eq D, Dj_imI_eq E, h1, h3]
  have hDk : (D : H →ₗ[ℝ] H) k0 = (E : H →ₗ[ℝ] H) k0 := by
    rw [← i0_mul_j0, D.2, E.2, hDi, hDj]
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hx : x = x.re • (1 : H) + x.imI • i0 + x.imJ • j0 + x.imK • k0 := by
    ext <;> simp [i0, j0, k0]
  have hD1 : (D : H →ₗ[ℝ] H) 1 = 0 := deriv_one _ D.2
  have hE1 : (E : H →ₗ[ℝ] H) 1 = 0 := deriv_one _ E.2
  rw [hx]
  simp only [map_add, map_smul, hD1, hE1, hDi, hDj, hDk]

/-- The inner derivation `x ↦ q x - x q`. -/
noncomputable def ad (q : H) : H →ₗ[ℝ] H where
  toFun x := q * x - x * q
  map_add' := by intro x y; simp only [mul_add, add_mul]; abel
  map_smul' := by intro c x; simp only [mul_smul_comm, smul_mul_assoc, smul_sub]; rfl

theorem ad_der (q : H) : ad q ∈ DerSub := by
  intro x y
  simp only [ad, LinearMap.coe_mk, AddHom.coe_mk, mul_sub, sub_mul]
  noncomm_ring

theorem params_ad_i0 : paramsLin ⟨ad i0, ad_der i0⟩ = (0, 0, 2) := by
  dsimp only [i0, j0, k0]
  ext <;> simp [paramsLin, params, ad, i0, j0, k0] <;> try ring

theorem params_ad_j0 : paramsLin ⟨ad j0, ad_der j0⟩ = (0, -2, 0) := by
  dsimp only [i0, j0, k0]
  ext <;> simp [paramsLin, params, ad, i0, j0, k0] <;> try ring

theorem params_ad_k0 : paramsLin ⟨ad k0, ad_der k0⟩ = (2, 0, 0) := by
  dsimp only [i0, j0, k0]
  ext <;> simp [paramsLin, params, ad, i0, j0, k0] <;> try ring

/-- The three inner derivations, as a family. -/
noncomputable def v : Fin 3 → DerSub :=
  ![ (⟨ad i0, ad_der i0⟩ : DerSub), (⟨ad j0, ad_der j0⟩ : DerSub),
     (⟨ad k0, ad_der k0⟩ : DerSub)]

theorem v_zero : v 0 = (⟨ad i0, ad_der i0⟩ : DerSub) := rfl
theorem v_one : v 1 = (⟨ad j0, ad_der j0⟩ : DerSub) := rfl
theorem v_two : v 2 = (⟨ad k0, ad_der k0⟩ : DerSub) := rfl

/-- The three inner derivations are linearly independent. -/
theorem ad_independent : LinearIndependent ℝ v := by
  rw [linearIndependent_iff'']
  intro s g hg hsum i
  have hsum' : ∑ j, g j • v j = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [hg j hj])]
    exact hsum
  have hp : paramsLin (∑ j, g j • v j) = 0 := by
    rw [hsum', map_zero]
  rw [map_sum] at hp
  simp only [map_smul, v_zero, v_one, v_two, params_ad_i0, params_ad_j0, params_ad_k0,
    Fin.sum_univ_three, smul_eq_mul] at hp
  have h1 : g 1 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hp
    simpa using this
  have h0 : g 0 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hp
    simpa using this
  have h2 : g 2 = 0 := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hp
    simpa using this
  fin_cases i <;> assumption

/-- The dimension of the space of derivations is three. -/
theorem finrank_der : Module.finrank ℝ DerSub = 3 := by
  haveI : Module.Finite ℝ DerSub := Module.Finite.of_injective paramsLin params_injective
  have hle : Module.finrank ℝ DerSub ≤ 3 := by
    have h := LinearMap.finrank_le_finrank_of_injective params_injective
    simpa [Module.finrank_prod, Module.finrank_self] using h
  have hge : 3 ≤ Module.finrank ℝ DerSub := by
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range v) : Submodule ℝ DerSub) = 3 := by
      rw [finrank_span_eq_card ad_independent]
      rfl
    have h := Submodule.finrank_le (R := ℝ) (M := DerSub) (Submodule.span ℝ (Set.range v))
    rwa [hspan] at h
  exact le_antisymm hle hge

end QuaternionDim

#print axioms QuaternionDim.params_injective
#print axioms QuaternionDim.ad_independent
#print axioms QuaternionDim.finrank_der
