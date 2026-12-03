import Formal.SHIGURE.Part3.SemanticChanges.NativeDerivedFixedOriginalMode
import Formal.SHIGURE.Part3.SemanticChanges.ComparisonContextRealizations

/-! # Restrict the original equations of supported fixed Set models

A supported comparison model is restricted along its actual syntax names.
Reading back yields the original equations on the retained variable
functions. The same maps occur in the actual pullback interchange and
in the strong transformation on the total comparisons.
-/

open CategoryTheory
open SHIGURE.DeclarationContext.Selected
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe j v

noncomputable section

namespace SHIGURE.SemanticChanges.TheoryPresentationData

variable {J : Type j} [Category.{v} J] (D : TheoryPresentationData J)
variable (W : D.DerivedFixedRepresentatives) (M : Structure D.fixedSignature)

section Written

variable (U : D.SupportedFixedCtx W)
variable {i k : J} (f : i ⟶ k)
variable (A : D.SelectedFixedModels U.val i M) (B : D.SelectedFixedModels U.val k M)

/-- Recover the original equation symbols from a written realization over
the independently specified fixed endpoint models. -/
def derivedOriginalWrittenEquiv :
    D.WrittenRealization W U M f A B ≃ D.DerivedOriginalSymbols W U M f A B :=
  (D.writtenValuesEquiv W U M f A B).trans (D.derivedOriginalSymbolsEquiv W U M f A B).symm

/-- Both routes evaluate exactly the same native model morphism. -/
theorem derivedOriginalWritten_evaluate (N : D.WrittenRealization W U M f A B) :
    (D.derivedOriginalMode W U M).evaluate f A B (D.derivedOriginalWrittenEquiv W M U f A B N) =
      (D.derivedFixedPrimitiveMode W U M).evaluate f A B (D.writtenValues W U M f A B N) := by
  change (D.derivedFixedPrimitiveMode W U M).evaluate f A B
    ((D.derivedOriginalSymbolsEquiv W U M f A B)
      ((D.derivedOriginalSymbolsEquiv W U M f A B).symm (D.writtenValues W U M f A B N))) = _
  rw [Equiv.apply_symm_apply]

end Written

section Restriction

variable {U V : D.SupportedFixedCtx W} (inside : U ≤ V)
variable {i k : J} (f : i ⟶ k)
variable (A : D.SelectedFixedModels V.val i M) (B : D.SelectedFixedModels V.val k M)

private abbrev small (i : J) (X : D.SelectedFixedModels V.val i M) :=
  (D.fixedRestriction (U := U.val) (V := V.val) inside i M).obj X

/-- Restrict the written comparison associated to the given H before
reading the resulting original equations. -/
def derivedOriginalRestrictSymbols (H : D.DerivedOriginalSymbols W V M f A B) :
    D.DerivedOriginalSymbols W U M f (D.small W M inside i A) (D.small W M inside k B) :=
  let N := (D.derivedOriginalWrittenEquiv W M V f A B).symm H
  D.derivedOriginalWrittenEquiv W M U f _ _ (D.restrictWritten W M inside f A B N)

/-- The selected original equations evaluate to the actual restriction
followed by the actual interchange with the selected pullback. -/
theorem derivedOriginalRestrict_evaluate (H : D.DerivedOriginalSymbols W V M f A B) :
    (D.derivedOriginalMode W U M).evaluate f _ _ (D.derivedOriginalRestrictSymbols W M inside f A B H) =
      (D.fixedRestriction (U := U.val) (V := V.val) inside i M).map
        ((D.derivedOriginalMode W V M).evaluate f A B H) ≫
      (eqToIso (D.derivedRestriction_pullback_eq W inside M f)).hom.app B := by
  let E := D.derivedOriginalWrittenEquiv W M V f A B
  let N := E.symm H
  have read : E N = H := E.apply_symm_apply H
  rw [derivedOriginalRestrictSymbols, D.derivedOriginalWritten_evaluate,
    D.restrictWritten_evaluate, ← D.derivedOriginalWritten_evaluate W M V f A B N, read]

/-- On each actual sort the restricted H is the original component of H
at the retained name. The two carrier equalities come from the same
source model and the same selected target pullback. -/
theorem derivedOriginalRestrict_component (H : D.DerivedOriginalSymbols W V M f A B)
    (s : (signature (U.val.val i)).SortType)
    (x : (D.small W M inside i A).model.obj.carrier s)
    (y : A.model.obj.carrier ((namesOfLE (inside i)).onSort s)) (same : HEq x y) :
    HEq (D.derivedStateValues W U M f (D.small W M inside i A) (D.small W M inside k B)
      (D.derivedOriginalRestrictSymbols W M inside f A B H).val s x)
      (D.derivedStateValues W V M f A B H.val ((namesOfLE (inside i)).onSort s) y) := by
  let E := D.derivedOriginalWrittenEquiv W M V f A B
  let N := E.symm H
  have read : E N = H := E.apply_symm_apply H
  change HEq ((FixedModel.Hom.modelHom ((D.derivedOriginalMode W U M).evaluate f _ _
    (D.derivedOriginalWrittenEquiv W M U f _ _ (D.restrictWritten W M inside f A B N)))).hom.onSort s x)
    ((FixedModel.Hom.modelHom ((D.derivedOriginalMode W V M).evaluate f A B H)).hom.onSort
      ((namesOfLE (inside i)).onSort s) y)
  rw [← read, D.derivedOriginalWritten_evaluate, D.derivedOriginalWritten_evaluate]
  exact D.restrictWritten_component W M inside f A B N s x y same

/-- Inclusion of retained names sends a variable sort to the same variable
sort in the larger presentation. -/
def derivedOriginalVariableName (s : {s : (signature (U.val.val i)).SortType //
    s ∉ Set.range (D.selectedFixedNames U.val i).onSort}) :
    {t : (signature (V.val.val i)).SortType // t ∉ Set.range (D.selectedFixedNames V.val i).onSort} := by
  refine ⟨(namesOfLE (inside i)).onSort s.val, ?_⟩
  rintro ⟨r, hr⟩
  have name : (D.fixedNames i).val.onSort r.val = s.val.val := congrArg Subtype.val hr
  apply s.property
  refine ⟨⟨r.val, ?_⟩, Subtype.ext name⟩
  change Declaration.sort ((D.fixedNames i).val.onSort r.val) ∈ (U.val.val i).declarations
  rw [name]
  exact s.val.property

/-- On an original variable the retained function is exactly the function
from H with the original name inclusion. -/
theorem derivedOriginalRestrict_variable (H : D.DerivedOriginalSymbols W V M f A B)
    (s : {s : (signature (U.val.val i)).SortType // s ∉ Set.range (D.selectedFixedNames U.val i).onSort})
    (x : (D.small W M inside i A).model.obj.carrier s.val)
    (y : A.model.obj.carrier (D.derivedOriginalVariableName W inside s).val)
    (same : HEq x y) :
    HEq ((D.derivedOriginalRestrictSymbols W M inside f A B H).val s x)
      (H.val (D.derivedOriginalVariableName W inside s) y) := by
  let original := D.derivedOriginalVariableName W inside s
  let restricted := D.derivedOriginalRestrictSymbols W M inside f A B H
  have h := D.derivedOriginalRestrict_component W M inside f A B H s.val x y same
  change HEq (D.derivedStateValues W U M f (D.small W M inside i A) (D.small W M inside k B)
    restricted.val s.val x) (D.derivedStateValues W V M f A B H.val original.val y) at h
  have smallRead :
      D.derivedStateValues W U M f (D.small W M inside i A) (D.small W M inside k B)
        restricted.val s.val x = restricted.val s x := by
    unfold derivedStateValues
    rw [dif_neg s.property]
  have originalRead : D.derivedStateValues W V M f A B H.val original.val y = H.val original y := by
    unfold derivedStateValues
    rw [dif_neg original.property]
  exact (heq_of_eq smallRead.symm).trans (h.trans (heq_of_eq originalRead))

private theorem selected_input_carrier (j : J) (X : D.SelectedFixedModels V.val j M)
    (s : (signature (U.val.val j)).SortType) :
    (D.small W M inside j X).model.obj.carrier s =
      X.model.obj.carrier ((namesOfLE (inside j)).onSort s) := by
  have reduct : (namesOfLE (inside j)).restrict X.model.obj =
      (D.small W M inside j X).model.obj :=
    congrArg (fun R : Model (theory (V.val.val j)) ⥤ Model (theory (U.val.val j)) => (R.obj X.model).obj)
      (Copying.restrictNativePresentation_eq (inside j))
  exact congrArg (fun S => S.carrier s) reduct.symm

private theorem selected_output_carrier (s : (signature (U.val.val i)).SortType) :
    (D.small W M inside k B).model.obj.carrier ((D.selectedRepresentative U.val f).onSort s) =
      B.model.obj.carrier ((D.selectedRepresentative V.val f).onSort ((namesOfLE (inside i)).onSort s)) :=
  (D.selected_input_carrier W M inside k B ((D.selectedRepresentative U.val f).onSort s)).trans
    (congrArg B.model.obj.carrier (Subtype.ext rfl))

/-- Reading at any argument of a retained variable gives the original
function on the same argument via the actual source and target carrier
identifications. The named reduct supplies both identifications. -/
theorem derivedOriginalRestrict_variable_apply (H : D.DerivedOriginalSymbols W V M f A B)
    (s : {s : (signature (U.val.val i)).SortType // s ∉ Set.range (D.selectedFixedNames U.val i).onSort})
    (x : (D.small W M inside i A).model.obj.carrier s.val) :
    cast (D.selected_output_carrier W M inside f B s.val)
        ((D.derivedOriginalRestrictSymbols W M inside f A B H).val s x) =
      H.val (D.derivedOriginalVariableName W inside s)
        (cast (D.selected_input_carrier W M inside i A s.val) x) := by
  let y := cast (D.selected_input_carrier W M inside i A s.val) x
  have read := D.derivedOriginalRestrict_variable W M inside f A B H s x y (cast_heq _ x).symm
  exact eq_of_heq ((cast_heq _ _).trans read)

/-- Direct named restriction of the original symbols agrees with the
strong transformation on the actual fixed semantics, with the same H. -/
theorem derivedOriginalRestrict_transport (H : D.DerivedOriginalSymbols W V M f A B) :
    D.derivedOriginalRestrictSymbols W M inside f A B H =
      (D.derivedOriginalMode W V M).transportSymbols (D.derivedOriginalMode W U M)
        (D.derivedFixedContextRestriction W inside M) f A B H := by
  let E := D.derivedOriginalMode W U M
  let F := D.derivedOriginalMode W V M
  let restrictedState : D.small W M inside i A ⟶
      (D.derivedFixedPullback W U M f).obj (D.small W M inside k B) :=
    (D.fixedRestriction (U := U.val) (V := V.val) inside i M).map (F.evaluate f A B H) ≫
      (eqToIso (D.derivedRestriction_pullback_eq W inside M f)).hom.app B
  change D.derivedOriginalRestrictSymbols W M inside f A B H =
    E.recover f (D.small W M inside i A) (D.small W M inside k B) restrictedState
  exact (E.recover_evaluate f _ _ _).symm.trans
    (congrArg (E.recover f _ _) (D.derivedOriginalRestrict_evaluate W M inside f A B H))

end Restriction

/-- The full supported context family of original equation presentations
uses the actual named fixed-model restriction and its comparisons. -/
def derivedOriginalContextEvaluation :=
  (D.derivedFixedContextFamily W M).primitiveEvaluation
    (fun U => D.derivedOriginalMode W U.unop M)

end SHIGURE.SemanticChanges.TheoryPresentationData
end
