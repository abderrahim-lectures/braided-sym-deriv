import Mathlib
import Research.BraidedSymDeriv.Basic

/-!
# Examples 2.3, 4.2, 4.3 and Proposition 4.4

The finite and coordinate examples of [Adrabi2026, v85]:

* `Example23`: the twisted product need not be associative or unital (Example 2.3).
* `UV`: `F_5[u,v]/(u^2,v^2)`, a reducedness counterexample (Example 4.2).
* `Example43`: `F_2 × F_2`, the characteristic-2 counterexample (Example 4.3).
* `TW`: `F_3[ε]/(ε^3)`, the two non-inclusions of Proposition 4.4.

Each statement is a closed computation on a finite type, discharged by
`decide`; no `native_decide`, no `sorry`.
-/

/-! ## Example 2.3: the twisted product need not be associative or unital -/

namespace Example23

/-- `A = K × K` with componentwise operations, over an arbitrary field. -/
abbrev A (K : Type) : Type := K × K

/-- The swap of the two factors. -/
def α (K : Type) (x : A K) : A K := Prod.swap x

theorem α_add (K : Type) [Field K] (x y : A K) : α K (x + y) = α K x + α K y := rfl
theorem α_mul (K : Type) [Field K] (x y : A K) : α K (x * y) = α K x * α K y := rfl
theorem α_involutive (K : Type) (x : A K) : α K (α K x) = x := rfl

/-- The twisted product `x·y = xy + α(xy)` of the commutative algebra. -/
def P (K : Type) [Field K] (x y : A K) : A K := x * y + α K (x * y)

def p (K : Type) [Field K] : A K := (1, 0)
def q (K : Type) [Field K] : A K := (0, 1)

/-- `(p·p)·q ≠ p·(p·q)`: the product is not associative. -/
theorem not_assoc (K : Type) [Field K] :
    P K (P K (p K) (p K)) (q K) ≠ P K (p K) (P K (p K) (q K)) := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [P, α, p, q, A, Prod.swap, Prod.fst_add, Prod.fst_mul, Prod.snd_add,
    Prod.snd_mul] at h1
  ring_nf at h1
  exact one_ne_zero h1

/-- No element is a left unit for `p`. -/
theorem no_unit (K : Type) [Field K] : ∀ u : A K, P K u (p K) ≠ p K := by
  intro u h
  have h1 := congrArg Prod.snd h
  have h2 := congrArg Prod.fst h
  simp only [P, α, p, A, Prod.swap, Prod.fst_add, Prod.fst_mul, Prod.snd_add,
    Prod.snd_mul] at h1 h2
  ring_nf at h1 h2
  exact zero_ne_one (h1.symm.trans h2)

end Example23

/-! ## Example 4.2: `F_5[u,v]/(u^2,v^2)` -/

namespace UV

/-- `A = K[u,v]/(u²,v²)` over `K = ZMod 5`, basis `1, u, v, uv` as `Fin 4`.
`α` fixes `u` and negates `v`. `D` sends `uv` to `uv` and the rest to `0`. -/
abbrev K := ZMod 5
abbrev V := Fin 4 → K

/-- Product of basis vectors `i, j` (bitmask: bit 0 is `u`, bit 1 is `v`). -/
def bmul (i j : Fin 4) : V := fun k =>
  if i.val &&& j.val = 0 ∧ k.val = i.val ||| j.val then 1 else 0

def mul (a b : V) : V := fun k =>
  ∑ i : Fin 4, ∑ j : Fin 4, a i * b j * bmul i j k

def alpha (a : V) : V := fun k => if k.val = 2 ∨ k.val = 3 then -a k else a k
def D (a : V) : V := fun k => if k.val = 3 then a 3 else 0
def e (i : Fin 4) : V := fun k => if k = i then 1 else 0

/-- Twisted product `x·y = xy + α(y)α(x)`. -/
def tmul (a b : V) : V := mul a b + mul (alpha b) (alpha a)

/-- `D` commutes with `α`. -/
theorem D_comm_alpha : ∀ i : Fin 4, D (alpha (e i)) = alpha (D (e i)) := by
  decide  -- explicit-proof-exempt: finite check on the four basis vectors

/-- `D` satisfies the twisted Leibniz rule on basis pairs. -/
theorem D_twisted : ∀ i j : Fin 4,
    D (tmul (e i) (e j)) = tmul (D (e i)) (e j) + tmul (e i) (D (e j)) := by
  decide  -- explicit-proof-exempt: finite check on the sixteen basis pairs

/-- `D` is not a derivation: the Leibniz rule fails at `(u, v)`. -/
theorem D_not_der : D (mul (e 1) (e 2)) ≠ mul (D (e 1)) (e 2) + mul (e 1) (D (e 2)) := by
  decide  -- explicit-proof-exempt: one closed instance at (u, v)

end UV

/-! ## Example 4.3: `F_2 × F_2` -/

namespace Example43

abbrev A : Type := Fin 2 → ZMod 2

/-- The swap of the two factors. -/
def α : A ≃+* A where
  toFun := fun v i => v (Fin.rev i)
  invFun := fun v i => v (Fin.rev i)
  left_inv := fun v => by funext i; simp
  right_inv := fun v => by funext i; simp
  map_mul' := fun u v => by funext i; simp [Pi.mul_apply]
  map_add' := fun u v => by funext i; simp [Pi.add_apply]

/-- `D(p) = D(q) = e = (1,1)`: the sum of the two coordinates, in each coordinate. -/
def D : A →+ A where
  toFun v := fun _ => v 0 + v 1
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp [Pi.add_apply, add_assoc, add_comm, add_left_comm]

/-- `D` commutes with `α`. -/
theorem comm : BraidedSymDeriv.Comm D α := by
  intro v
  funext i
  simp [D, α, add_comm]

/-- `D` satisfies the twisted identity on all four pairs. -/
theorem twisted : BraidedSymDeriv.TwistedAlpha α D := by
  unfold BraidedSymDeriv.TwistedAlpha
  decide -- explicit-proof-exempt: finite computation on a finite type

/-- `D` is not a derivation. -/
theorem not_der : ¬ BraidedSymDeriv.Der D := by
  intro h
  have h1 := h (fun i => if i = 0 then 1 else 0) (fun i => if i = 0 then 1 else 0)
  revert h1
  decide -- explicit-proof-exempt: finite computation on a finite type

end Example43

/-! ## Proposition 4.4: `F_3[ε]/(ε^3)` -/

namespace TW

/-- `A = F_3[ε]/(ε³)`, basis `1, ε, ε²` as `Fin 3`; `α(ε) = -ε`. `D1` keeps
`ε` and `ε²`; `dd` is `d(ε^i) = i ε^i`. The checks are on basis pairs; both
sides of each identity are bilinear in the pair. -/
abbrev K := ZMod 3
abbrev V := Fin 3 → K

def mul (a b : V) : V := fun k =>
  ∑ i : Fin 3, ∑ j : Fin 3, if i.val + j.val = k.val then a i * b j else 0
def alpha (a : V) : V := fun k => if k.val = 1 then -a k else a k
def D1 (a : V) : V := fun k => if k.val = 0 then 0 else a k
def dd (a : V) : V := fun k => (k.val : K) * a k
def e (i : Fin 3) : V := fun k => if k = i then 1 else 0
def tmul (a b : V) : V := mul a b + mul (alpha b) (alpha a)

theorem D1_comm_alpha : ∀ i : Fin 3, D1 (alpha (e i)) = alpha (D1 (e i)) := by
  decide  -- explicit-proof-exempt: finite check on the three basis vectors

theorem D1_alphader : ∀ i j : Fin 3,
    D1 (mul (e i) (e j)) = mul (D1 (e i)) (alpha (e j)) + mul (alpha (e i)) (D1 (e j)) := by
  decide  -- explicit-proof-exempt: finite check on the nine basis pairs

theorem D1_not_twisted :
    D1 (tmul (e 1) (e 1)) ≠ tmul (D1 (e 1)) (e 1) + tmul (e 1) (D1 (e 1)) := by
  decide  -- explicit-proof-exempt: one closed instance at (ε, ε)

theorem dd_comm_alpha : ∀ i : Fin 3, dd (alpha (e i)) = alpha (dd (e i)) := by
  decide  -- explicit-proof-exempt: finite check on the three basis vectors

theorem dd_der : ∀ i j : Fin 3,
    dd (mul (e i) (e j)) = mul (dd (e i)) (e j) + mul (e i) (dd (e j)) := by
  decide  -- explicit-proof-exempt: finite check on the nine basis pairs

theorem dd_not_alphader :
    dd (mul (e 1) (e 1)) ≠ mul (dd (e 1)) (alpha (e 1)) + mul (alpha (e 1)) (dd (e 1)) := by
  decide  -- explicit-proof-exempt: one closed instance at (ε, ε)

end TW

#print axioms Example23.not_assoc
#print axioms Example23.no_unit
#print axioms UV.D_twisted
#print axioms Example43.twisted
#print axioms TW.D1_not_twisted
#print axioms TW.dd_not_alphader
