import Formal.SHIGURE.Part4.DeformationsObstructions.MultiZero

/-! # The point cut out by one coordinate in Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra MvPolynomial
variable (k : Type) [CommRing k]

namespace Test

/-- The algebra of a point presented with one superfluous variable. -/
def origin : Generators k k Unit :=
  Generators.ofAlgHom (aeval (0 : Unit → k)) (fun y => ⟨C y,aeval_C _ _⟩)

/-- The coordinate is itself a relation in this presentation. -/
def coordinate : (origin k).toExtension.ker :=
  ⟨X (), by
    rw [origin,Conormal.polynomial_kernel]
    exact aeval_X (0 : Unit → k) ()⟩

/-- The Jacobian sends a direction to its value on the coordinate relation. -/
theorem coordinate_apply (v : Unit → k) :
    read (origin k) (jacobian (origin k) v) (coordinate k) = v () := by
  rw [jacobian_apply,directional]
  change FirstOrder.row _ (X ()) ⬝ᵥ v = _
  rw [FirstOrder.row_X,single_one_dotProduct]

/-- Keeping the ambient direction would include a spurious tangent vector. -/
theorem unit_not_tangent [Nontrivial k] : (fun _ => (1 : k)) ∉ Tangent (origin k) := by
  intro h
  have e := coordinate_apply k (fun _ => 1)
  rw [LinearMap.mem_ker.mp h] at e
  exact zero_ne_one e

/-- The functional is nonzero but has zero class in the first Ext group. -/
theorem killed [Nontrivial k] :
    ∃ f : Functional (origin k), f ≠ 0 ∧ extOne (origin k) (classOf (origin k) f) = 0 := by
  refine ⟨jacobian (origin k) (fun _ => 1),unit_not_tangent k,?_⟩
  rw [(class_zero _ _).mpr ⟨-(fun _ => 1),by rw [map_neg,neg_add_cancel]⟩,map_zero]

end Test

end SHIGURE.Mixed
