import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveInterpretationTransport
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalTotal

/-! # Representative transport in the actual total category

Theorem 7.6 and Construction 2.5: equivalent actual interpretations give the
same quotient theory arrow, and transporting the raw primitive data gives
the same entire `TotalModel` arrow. The state comparison is proved on the
original carriers, including the cast induced by the quotient arrow equality.

## Implementation notes

The quotient equality is generated from the supplied interpretation
equivalence. A separate model-arrow transport API exposes its carrier cast,
so equality in the dependent Grothendieck morphism type is obtained without
assuming equality of completed total arrows.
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
