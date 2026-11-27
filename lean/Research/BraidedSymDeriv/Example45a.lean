import Mathlib

/-!
# Example 4.5(a): the transpose on `M_2(F_3)`

Let `A = M_2(F_3)`, let `α` be the transpose (an involutive
anti-automorphism), and let `g = E_12 - E_21` be skew for `α`. The inner
derivation `D(x) = gx - xg` commutes with `α`, satisfies the `σ_α`-Leibniz
rule and is a derivation, but it is not an `α`-derivation. This is the first
half of Example 4.5 of [Adrabi2026, v85].

The proofs are structural: the Leibniz rule for a commutator, commutation
with the transpose from `gᵀ = -g`, and the twisted rule composed from them.
One closed computation at the pair `(E_11, E_12)` supplies the negative half.
No `native_decide`, no `sorry`.
-/

open Matrix

namespace Example45a

abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 3)

/-- `g = E_12 - E_21`, skew for the transpose. -/
def gM : M2 := fun i j =>
  match (i.val, j.val) with
  | (0, 1) => (1 : ZMod 3)
  | (1, 0) => (-1 : ZMod 3)
  | _ => 0

def e11 : M2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0
def e12 : M2 := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- The transpose, the involutive anti-automorphism `α`. -/
def trans (x : M2) : M2 := fun i j => x j i

/-- The inner derivation `D(x) = gx - xg`. -/
def Dm (x : M2) : M2 := gM * x - x * gM

/-- The `σ_α`-symmetrized product `xy + α(y)α(x)`. -/
def symp (x y : M2) : M2 := x * y + trans y * trans x

lemma trans_eq_transpose (x : M2) : trans x = Matrix.transpose x := rfl

lemma trans_gM : Matrix.transpose gM = -gM := by decide

lemma Dm_add (x y : M2) : Dm (x + y) = Dm x + Dm y := by
  simp only [Dm, Matrix.mul_add, add_mul]
  abel

/-- `Dm` satisfies the ordinary Leibniz rule. -/
theorem Dm_der (x y : M2) : Dm (x * y) = Dm x * y + x * Dm y := by
  simp only [Dm, Matrix.mul_sub, sub_mul]
  noncomm_ring

/-- `Dm` commutes with the transpose, because `g` is skew. -/
theorem Dm_comm_trans (x : M2) : trans (Dm x) = Dm (trans x) := by
  simp only [trans_eq_transpose, Dm, Matrix.transpose_sub, Matrix.transpose_mul, trans_gM]
  noncomm_ring

/-- `Dm` satisfies the `σ_α`-Leibniz rule. -/
theorem Dm_symp (x y : M2) : Dm (symp x y) = symp (Dm x) y + symp x (Dm y) := by
  have h1 : Dm (x * y) = Dm x * y + x * Dm y := Dm_der x y
  have h2 : Dm (trans y * trans x)
      = Dm (trans y) * trans x + trans y * Dm (trans x) := Dm_der (trans y) (trans x)
  have h3 : Dm (trans y) = trans (Dm y) := (Dm_comm_trans y).symm
  have h4 : Dm (trans x) = trans (Dm x) := (Dm_comm_trans x).symm
  simp only [symp, Dm_add, h1, h2, h3, h4]
  abel

/-- `Dm` is not an `α`-derivation: the rule fails at `(E_11, E_12)`. -/
theorem Dm_not_alpha :
    ¬ ∀ x y : M2, Dm (x * y) = Dm x * trans y + trans x * Dm y := by
  intro h
  have h2 : Dm (e11 * e12) 0 0
      ≠ (Dm e11 * trans e12 + trans e11 * Dm e12) 0 0 := by decide
  exact h2 (by rw [h e11 e12])

/-- The complete witness of Example 4.5(a). -/
theorem witness :
    ¬ (∀ x y : M2, Dm (x * y) = Dm x * trans y + trans x * Dm y)
      ∧ (∀ x y : M2, Dm (symp x y) = symp (Dm x) y + symp x (Dm y))
      ∧ (∀ x : M2, trans (Dm x) = Dm (trans x))
      ∧ (∀ x y : M2, Dm (x * y) = Dm x * y + x * Dm y) :=
  ⟨Dm_not_alpha, Dm_symp, Dm_comm_trans, Dm_der⟩

end Example45a

#print axioms Example45a.witness
