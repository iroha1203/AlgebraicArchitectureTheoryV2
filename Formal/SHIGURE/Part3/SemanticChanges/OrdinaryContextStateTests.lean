import Formal.SHIGURE.Part3.SemanticChanges.NativeOrdinaryContextPastingEquality
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonExamples

/-! # Testing state transport on the actual two-sort model

## Implementation notes

Both paths are the identity functor on the same strict row. The test arrow
exchanges the two Boolean values on each sort. Replacing its state by the
identity breaks both readouts, even though the functor square still commutes.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.OrdinaryContextStateExamples

open CategoryTheory NativeFixedReduct PrimitiveGroupoidExamples

/-- A context with one object and only its identity. -/
private abbrev Index := Discrete PUnit.{1}
/-- The unique context. -/
private abbrev point : Index := Discrete.mk PUnit.unit
/-- Use the category of models of the original two-sort theory. -/
private abbrev row : Indexᵒᵖ ⥤ Cat.{0,1} :=
  (Functor.const Indexᵒᵖ).obj (Cat.of (Model PrimitiveComparisonExamples.theory))
/-- The same path is used for both readings. -/
private abbrev path := 𝟭 (TotalCategory row.toPseudoFunctor')
/-- The original full model over the unique context. -/
private def endpoint : TotalCategory row.toPseudoFunctor' := ⟨point, fullModel⟩
/-- The simultaneous Boolean swap over the identity. -/
private def exchange : endpoint ⟶ endpoint := ⟨𝟙 point, swap.hom⟩

/-- The original simultaneous swap is the transported state. -/
theorem swap_transport :
    OrdinaryContextStateTransport (F := row) (K := row) path path exchange swap.hom :=
  HEq.rfl

/-- Reading the identity instead would send false to the wrong value. -/
theorem identity_not_transport :
    ¬ OrdinaryContextStateTransport (F := row) (K := row) path path exchange (𝟙 fullModel) := by
  intro h
  change HEq (𝟙 fullModel) swap.hom at h
  exact Bool.false_ne_true
    (congrArg (fun f : fullModel ⟶ fullModel => f.hom.onSort false false) (eq_of_heq h))

/-- The two actual readings of the original swap agree. -/
theorem swap_agreement :
    OrdinaryContextStatePastingAgreement (F := row) (K := row) path path exchange swap.hom swap.hom :=
  HEq.rfl

/-- The readings disagree if only the first state is replaced by the identity. -/
theorem identity_swap_not_agreement :
    ¬ OrdinaryContextStatePastingAgreement (F := row) (K := row) path path exchange
      (𝟙 fullModel) swap.hom :=
  identity_not_transport

end SHIGURE.SemanticChanges.OrdinaryContextStateExamples
