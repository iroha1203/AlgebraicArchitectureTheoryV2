import Formal.SHIGURE.Part3.ConstrainedChanges.RuleWordMeaningExamples
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeRuleTransportFields

/-! # Integer comparisons for a moving rule in Setting 22.4

## Implementation notes

The nullary rule of Chapter 8 has a single record with integer automorphisms.
Its transport functors are identities, so their graphs alone cannot distinguish
choices of unit and compositor. Reading both directions of each comparison
detects their signs. Changing just the compositor preserves invertibility
and tests the triangle equation independently.
-/

namespace SHIGURE.Reconstruction.Relative.Examples

open CategoryTheory ConstrainedChanges ConstrainedChanges.Examples.IntegerWords

/-- The degree-one unit and degree-minus-one compositor of Definition 8.1
pass all four tests on the primitive transport data of Setting 22.4. -/
theorem twisted_transport_valid :
    TransportFields.Valid allowed (fun _ _ f => (records twist).map f)
      ((records twist).unit, fun _ _ _ f g => (records twist).comp f g) :=
  ((TransportFields.transport allowed).symm (records twist)).2.property

/-- The zero-degree compositor from the same model breaks the left unit
triangle at the unique record, even though it is a natural isomorphism. -/
theorem untwisted_compositor_not_valid :
    ¬ TransportFields.Valid allowed (fun _ _ f => (records twist).map f)
      ((records twist).unit, fun _ _ _ f g => (records 1).comp f g) := by
  intro h
  exact (by decide : (1 : ℤ) ≠ 0) (h.left_triangle (𝟙 (Discrete.mk ())) (SingleObj.star Label))

/-- Reassembly recovers the admissible family of Chapter 8. The actual
comparison tables of Setting 22.4 retain the two opposite pairs of degrees. -/
theorem twisted_transport_tables :
    let a := Discrete.mk ()
    let x := SingleObj.star Label
    let t := (TransportFields.rows allowed).assemble.symm (records twist)
    semanticRuleFamily ((TransportFields.rows allowed).assemble t) =
        semanticRuleFamily (records twist) ∧
      ((t.2.val.1 a).entries.value x).val = (twist, Multiplicative.ofAdd (-1 : ℤ)) ∧
      ((t.2.val.2 a a a (𝟙 a) (𝟙 a)).entries.value x).val =
        (Multiplicative.ofAdd (-1 : ℤ), twist) := by
  intro a x t
  let A := (TransportFields.rows allowed).assemble t
  have h : A = records twist := Equiv.apply_symm_apply _ _
  refine ⟨congrArg semanticRuleFamily h, ?_⟩
  change (((A.unit a).hom.app x, (A.unit a).inv.app x) : Label × Label) = _ ∧
    (((A.comp (𝟙 a) (𝟙 a)).hom.app x, (A.comp (𝟙 a) (𝟙 a)).inv.app x) : Label × Label) = _
  rw [h]
  exact ⟨rfl, rfl⟩

end SHIGURE.Reconstruction.Relative.Examples
