import Formal.SHIGURE.Part7.LocalReconstruction.RelativeComparisonFields
import Formal.SHIGURE.Part6.ObservationSufficiency.Family.Example

/-! # Two-point endpoint comparisons in Setting 22.4

## Implementation notes

Use the same fixed endpoint of Construction 20.5 for both coherence tests.
Replacing every edge by the exchange keeps each edge naturally invertible
while violating the unit equation. The moving rule also tests the two
entries of β at a record whose label changes under the input exchange.
-/

namespace SHIGURE.Reconstruction.Relative.Examples

open CategoryTheory ConstrainedChanges SolutionFamily SolutionFamily.TwoPoint ComparisonFields

/-- The fixed rule of Construction 20.5 gives coherent identity comparisons
even over the input that exchanges the two points. -/
theorem fixed_endpoint_coherent :
    let P := fixedEndpoint endpoint Inputs
    Coherent (constant Inputs (Discrete Unit)) (constant Inputs (Core (Type 0)))
      P.app (fun _ _ τ => P.naturality τ) := by
  intro P
  exact ⟨P.unit, P.composition⟩

/-- Each proposed edge in Setting 22.4 is a natural isomorphism. Its
component at the identity input arrow sends false to true. -/
theorem swap_edges_not_coherent :
    let F := constant Inputs (Discrete Unit)
    let G := constant Inputs (Core (Type 0))
    let p := (fixedEndpoint endpoint Inputs).app
    let e : Edges F G p := fun _ _ _ =>
      (Functor.const (Discrete Unit)).mapIso (input.mapIso (asIso swap))
    ¬ Coherent F G p e := by
  intro F G p e h
  exact Ne.symm Bool.false_ne_true
    (congrArg (fun f : model ⟶ model => f.iso.hom false) (h.unit point ⟨()⟩))

/-- Reading and assembling the moving rule of Construction 20.5 recovers
the entire comparison. Both primitive slots of β over the exchange are
identities, although the record moves from false to true. -/
theorem moving_endpoint_tables :
    let t := (tables _ _).assemble.symm movingEndpoint
    (tables _ _).assemble t = movingEndpoint ∧
      HEq ((t.2.val point point swap).entries.value ⟨false⟩).val (𝟙 model, 𝟙 model) := by
  intro t
  let P := (tables _ _).assemble t
  have h : P = movingEndpoint := Equiv.apply_symm_apply _ _
  refine ⟨h, ?_⟩
  rw [edge_pair]
  change HEq ((P.naturality swap).hom.app ⟨false⟩, (P.naturality swap).inv.app ⟨false⟩)
    (𝟙 model, 𝟙 model)
  rw [h]
  exact HEq.rfl

end SHIGURE.Reconstruction.Relative.Examples
