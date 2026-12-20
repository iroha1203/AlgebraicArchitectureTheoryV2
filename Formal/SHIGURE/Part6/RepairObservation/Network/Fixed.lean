import Formal.SHIGURE.Part6.RepairObservation.Network.Primitive
import Formal.SHIGURE.Part6.RepairObservation.Network.ThreeCells
import Formal.SHIGURE.Part4.Ariadne.CellDiagramClosed
import Mathlib.LinearAlgebra.Pi

/-! # The common input kernel of Construction 21.1

## Implementation notes

Take the intersection of the kernels of the two linear parts. Only the
constant terms are checked at zero. The reverse implication of the
membership test ensures that this submodule retains all admissible
parameters. It need not make any fixed edge constant as the input varies.
-/

namespace SHIGURE.Ariadne.Network.Primitives
universe u p v w t r s
variable {R : Type u} {P : Type p} {A : Type v}
  [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  (D : Primitives R P A K) (U : Closed K)

/-- Restrict the linear part of the actual discrepancy to the fixed faces. -/
def fixedMap : P →ₗ[R] (U.faces → A) :=
  LinearMap.pi fun f => (LinearMap.proj f.val).comp D.defectMap

/-- The linear part of the script comparison uses the specified face
coefficients. The translation of a suffix cancels by `evaluate_shift`. -/
def comparisonMap : P →ₗ[R] (K.G → A) := (tripleMap D.M K).comp D.C

/-- Construction 21.1. The input module is the simultaneous kernel on
the entire ambient parameter space. -/
def input : Submodule R P := LinearMap.ker (D.fixedMap U) ⊓ LinearMap.ker D.comparisonMap

/-- Kernel membership tests precisely the homogeneous conditions. -/
theorem mem_input (v : P) :
    v ∈ D.input U ↔ (∀ f ∈ U.faces, D.defectMap v f = 0) ∧ tripleMap D.M K (D.C v) = 0 := by
  change D.fixedMap U v = 0 ∧ _ ↔ _
  exact and_congr
    ⟨fun h f hf => congrFun h ⟨f, hf⟩, fun h => funext fun f => h f.val f.property⟩
    Iff.rfl

/-- Before requiring a valid origin, the comparison test is an affine equation. -/
theorem comparison_affine (v : P) :
    tripleMap D.M K (D.comparisons v) = tripleMap D.M K D.c₀ + D.comparisonMap v :=
  map_add _ _ _

/-- Construction 21.1. The zero-input hypotheses concern only the constants
of the primitive fixed-face and three-cell equations. -/
theorem mem_input_iff
    (fixed : ∀ f ∈ U.faces, D.delta 0 f = 0)
    (pasted : tripleMap D.M K D.c₀ = 0) (v : P) :
    v ∈ D.input U ↔ (∀ f ∈ U.faces, D.delta v f = 0) ∧
      tripleMap D.M K (D.comparisons v) = 0 := by
  rw [D.mem_input, D.comparison_affine, pasted, zero_add]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  rw [D.delta_affine, ← D.delta_zero, Pi.add_apply, fixed f hf, zero_add]

/-- Construction 21.1. Exactly the inputs in the common kernel give the
required equalities of actual operations on all states. -/
theorem mem_input_iff_laws
    (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))
    (fixed : ∀ f ∈ U.faces, D.delta 0 f = 0)
    (pasted : tripleMap D.M K D.c₀ = 0) (v : P) :
    v ∈ D.input U ↔
      (∀ f ∈ U.faces, ∀ z,
        D.compare v f (evaluate D.M (D.translations v) (K.left f) z) =
          evaluate D.M (D.translations v) (K.right f) z) ∧
      (∀ g z, scriptValue D.M K (D.comparisons v) (K.upper g) + z =
        scriptValue D.M K (D.comparisons v) (K.lower g) + z) := by
  rw [D.mem_input_iff U fixed pasted, tripleMap_eq_zero_iff]
  refine and_congr ?_ Iff.rfl
  exact forall_congr' fun f => forall_congr' fun _ =>
    (face_law_iff D.M K (D.translations v) (D.comparisons v) f (align f)).symm

/-- A repair supported away from the fixed edges preserves their current
input values, even when the parameters change those values. -/
theorem fixed_edge (h : Edge V → A) (hh : ∀ e ∈ U.edges, h e = 0)
    (v : P) (e : Edge V) (he : e ∈ U.edges) (z : A) :
    D.M e z + (D.translations v + h) e = D.edge v e z := by
  rw [D.corrected_edge, hh e he, zero_add]

variable {I : Type*} [AddCommGroup I] [Module R I]

/-- Every point of a known-information fiber is realized. Starting with
one point, addition by the whole kernel gives exactly this fiber. -/
def fiberEquiv (L : D.input U →ₗ[R] I) (s : I) (v₀ : D.input U) (hv : L v₀ = s) :
    LinearMap.ker L ≃ {v : D.input U // L v = s} where
  toFun n := ⟨v₀ + n.val, by rw [map_add, hv, LinearMap.mem_ker.mp n.property, add_zero]⟩
  invFun v := ⟨v.val - v₀, by rw [LinearMap.mem_ker, map_sub, v.property, hv, sub_self]⟩
  left_inv n := Subtype.ext (add_sub_cancel_left _ _)
  right_inv v := Subtype.ext (add_sub_cancel _ _)

/-- The fiber parametrization keeps the actual ambient parameter. -/
theorem fiberEquiv_apply (L : D.input U →ₗ[R] I) (s : I) (v₀ : D.input U)
    (hv : L v₀ = s) (n : LinearMap.ker L) :
    (D.fiberEquiv U L s v₀ hv n).val.val = v₀.val + n.val.val := rfl

end SHIGURE.Ariadne.Network.Primitives
