import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveInterpretationTransport
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalTotal
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMapExamples

/-! # Representative transport in the actual total category

Theorem 7.6 and Construction 2.5: equivalent actual interpretations give the
same quotient theory arrow, and transporting the raw primitive data gives
the same entire `TotalModel` arrow. The state comparison is proved on the
original carriers, including the cast induced by the quotient arrow equality.

## Implementation notes

The quotient equality is generated from the supplied interpretation
equivalence. A separate model-arrow transport API exposes its carrier cast,
so equality in the dependent Grothendieck morphism type is obtained without
assuming equality of completed total arrows. The example changes a genuine
positive-conjunction interpretation to its syntactically distinct unit
composite and retains independently chosen restricted and full models.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.PrimitiveModelMap

open CategoryTheory

variable {S T : Theory.{u}} {i i' i'' : Interpretation S T}
  {A : Model S} {B : Model T}

/-- Construction 2.5 API: transport a state arrow along equality of actual
quotient theory arrows, using the induced equality of model objects. -/
def transportModelHom {f g : S ⟶ T} (same : f = g)
    (h : A ⟶ (Theory.modelPullback f).obj B) : A ⟶ (Theory.modelPullback g).obj B :=
  h ≫ eqToHom (congrArg (fun q : S ⟶ T => (Theory.modelPullback q).obj B) same)

/-- API normal form: quotient-arrow transport casts exactly the original state value. -/
theorem transportModelHom_apply {f g : S ⟶ T} (same : f = g)
    (h : A ⟶ (Theory.modelPullback f).obj B)
    (s : S.signature.SortType) (x : A.obj.carrier s) :
    (transportModelHom same h).hom.onSort s x =
      cast (congrArg
        (fun q : S ⟶ T => ((Theory.modelPullback q).obj B).obj.carrier s) same)
        (h.hom.onSort s x) := by
  simp only [transportModelHom, Model.comp_apply, Model.eqToHom_apply]

/-- Theorem 7.6: raw representative transport gives the state transport
induced by equality in the actual quotient theory category. -/
theorem transportInterpretation_toModelHom_quotient (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) :
    (transportInterpretation same H).toModelHom =
      transportModelHom ((Theory.ofInterpretation_eq_iff i i').2 same) H.toModelHom := by
  apply Model.hom_ext
  intro s x
  simp only [toModelHom_apply, transportInterpretation_apply, transportModelHom_apply]

/-- The base of representative transport is the same actual quotient theory arrow. -/
theorem transportInterpretation_toTotalHom_theory (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) :
    TotalModel.theory (transportInterpretation same H).toTotalHom =
      TotalModel.theory H.toTotalHom :=
  (Theory.ofInterpretation_eq_iff i' i).2 same.symm

/-- Theorem 7.6: changing a representative retains the entire actual
`TotalModel` arrow, including its dependent state component. -/
theorem transportInterpretation_toTotalHom (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) :
    (transportInterpretation same H).toTotalHom = H.toTotalHom := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    (transportInterpretation same H).toTotalHom H.toTotalHom
    (transportInterpretation_toTotalHom_theory same H)
  change (transportInterpretation same H).toModelHom = H.toModelHom ≫ eqToHom _
  rw [transportInterpretation_toModelHom_quotient same H]
  rfl

/-- The actual total state readout retains the original carrier values by the
same sort equality used in the raw representative transport. -/
theorem transportInterpretation_toTotalHom_apply (same : i.Equivalent i')
    (H : PrimitiveModelMap i A B) (s : S.signature.SortType) (x : A.obj.carrier s) :
    (TotalModel.state (transportInterpretation same H).toTotalHom).hom.onSort s x =
      cast (congrArg B.obj.carrier (congrFun same.onSort_eq s)) (H.onSort s x) :=
  transportInterpretation_apply same H s x

/-- Two-stage raw representative transport and direct transport give the
same actual total arrow, using the previously proved raw coherence. -/
theorem transportInterpretation_trans_toTotalHom (first : i.Equivalent i')
    (second : i'.Equivalent i'') (H : PrimitiveModelMap i A B) :
    (transportInterpretation second (transportInterpretation first H)).toTotalHom =
      (transportInterpretation (first.trans second) H).toTotalHom := by
  rw [transportInterpretation_trans]

end SHIGURE.SemanticChanges.PrimitiveModelMap

namespace SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples

open CategoryTheory PrimitiveComparisonExamples PrimitiveModelMap

/-- A raw change under the genuine positive-conjunction translation; its
independently chosen endpoint relation and domain conditions differ. -/
def original : PrimitiveModelMap interpretation (model false false) (model true true) :=
  ⟨fun _ x => x, restricted_to_full_preserves⟩

/-- A unit composite is a different raw representative of the same theory arrow. -/
def unitRepresentative : Interpretation theory theory :=
  interpretation.comp (Interpretation.identity theory)

/-- The representative change is generated by the actual interpretation unit law. -/
theorem unitRepresentative_equivalent : unitRepresentative.Equivalent interpretation :=
  Interpretation.comp_id interpretation

/-- The unit-composite operation AST contains strict argument bindings,
whereas the original replacement is a primitive application. -/
theorem unitRepresentative_operation_ne :
    unitRepresentative.translation.operation (.total ()) ≠
      interpretation.translation.operation (.total ()) := by
  intro impossible
  cases impossible

/-- Transport the original raw change to the distinct unit-composite representative. -/
def changedRepresentative : PrimitiveModelMap unitRepresentative
    (model false false) (model true true) :=
  transportInterpretation unitRepresentative_equivalent.symm original

/-- Both distinct AST representatives recover exactly the same actual total arrow. -/
theorem changedRepresentative_toTotalHom :
    changedRepresentative.toTotalHom = original.toTotalHom :=
  transportInterpretation_toTotalHom unitRepresentative_equivalent.symm original

/-- Every original Boolean input survives total readout under the new representative. -/
theorem changedRepresentative_apply (s : Bool) (x : Bool) :
    (TotalModel.state changedRepresentative.toTotalHom).hom.onSort s x = x := rfl

end SHIGURE.SemanticChanges.PrimitiveRepresentativeExamples
