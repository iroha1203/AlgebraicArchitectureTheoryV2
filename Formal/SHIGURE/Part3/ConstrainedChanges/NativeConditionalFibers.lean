import Formal.SHIGURE.Part3.ConstrainedChanges.NativeAdmissibleRuleFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.StrictConditionalFamily

/-! # Conditional fibers of independently tested native records

Construction 8.8 is applied to the original raw structures, carrier functions,
chosen decorations, and independent Law and primitive-preservation tests.
The forgetful functor is constructed from those tests. Its faithfulness is
not required: all comparisons of decorations remain in the record fiber.
-/

universe u j hj e
noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeConditional

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

variable {S T : Theory.{u}} (i : Interpretation S T)
  (J : NativeRuleRecords.NativeDecorations.{u,j,hj} i)
  (extra : PrimitiveRecords.Raw J → Prop)

/-- Independent semantic admissibility tests the two original Laws and the actual primitive functions. -/
abbrev Admitted := PrimitiveRecords.Adm (NativeRuleRecords.tests i J extra)

/-- The original primitive preservation proofs generate the actual total-model arrow and its endpoint comparisons. -/
def readout : Admitted i J extra ⥤ ChangeGroupoid TotalModel :=
  NativeRuleRecords.realChangeFunctorNative i J extra

variable (side : EndpointChoice) (a : ModelGroupoid TotalModel.{u})

/-- Every independent record is paired with its specified source or target identification. -/
abbrev Endpoint := RecordEndpointFiber (readout i J extra) side a

variable {E : Type e} (evaluation : Endpoint i J extra side a ⥤ Discrete E) (V : Set E)

/-- Equation 8.1 retains the original record, its full fixed identification, and the unique subset witness. -/
abbrev Solutions := EvaluatedFiber evaluation V

/-- Any independently admitted record and any allowed evaluation at its specified identification define a solution. -/
def solution (c : Admitted i J extra)
    (α : ((readout i J extra) ⋙ side.functor TotalModel).obj c ≅ a)
    (value : V)
    (computed : (evaluation.obj (endpointFiberObj _ a c α)).as = value.val) :
    Solutions i J extra side a evaluation V :=
  conditionalFiberObj ((readout i J extra) ⋙ side.functor TotalModel) a evaluation V c α value computed

/-- The construction retains the entire original decorated record and the supplied identification and value. -/
theorem solution_components (c : Admitted i J extra)
    (α : ((readout i J extra) ⋙ side.functor TotalModel).obj c ≅ a)
    (value : V)
    (computed : (evaluation.obj (endpointFiberObj _ a c α)).as = value.val) :
    (solution i J extra side a evaluation V c α value computed).fst.fst = c ∧
    (solution i J extra side a evaluation V c α value computed).fst.iso = α ∧
    (solution i J extra side a evaluation V c α value computed).snd.as = value := ⟨rfl, rfl, rfl⟩

/-- The compatible comparisons are the original decorated comparisons satisfying the written endpoint equation. -/
abbrev CompatibleComparison (x y : Solutions i J extra side a evaluation V) :=
  {γ : x.fst.fst ⟶ y.fst.fst //
    ((readout i J extra) ⋙ side.functor TotalModel).map γ ≫ y.fst.iso.hom = x.fst.iso.hom}

/-- Recover every conditional comparison, including nontrivial decoration loops, from its original compatible record comparison. -/
def comparisonEquiv (x y : Solutions i J extra side a evaluation V) :
    (x ⟶ y) ≃ CompatibleComparison i J extra side a evaluation V x y where
  toFun f := ⟨f.fst.fst, endpointFiber_hom_condition _ a f.fst⟩
  invFun γ := by
    let edge : x.fst ⟶ y.fst := endpointFiberHom _ a γ.val γ.property
    have values : x.snd.as.val = y.snd.as.val :=
      (Discrete.eq_of_hom x.iso.hom).symm.trans
        ((Discrete.eq_of_hom (evaluation.map edge)).trans (Discrete.eq_of_hom y.iso.hom))
    exact ⟨edge, eqToHom (Discrete.ext (Subtype.ext values)), Subsingleton.elim _ _⟩
  left_inv f := by
    apply CategoricalPullback.hom_ext
    · apply CategoricalPullback.hom_ext
      · rfl
      · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  right_inv γ := Subtype.ext rfl

/-- The two-stage strict fiber keeps the original record and changes only its displayed actual arrow. -/
abbrev StrictSolutions := EvaluatedFiber
  ((strictEndpointPresentation (readout i J extra) side a).functor ⋙ evaluation) V

/-- Existing expansion and actual-arrow replacement give the strict conditional equivalence for this same native record. -/
def strictEquivalence :
    StrictSolutions i J extra side a evaluation V ≌ Solutions i J extra side a evaluation V :=
  evaluatedPresentation (strictEndpointPresentation (readout i J extra) side a) evaluation V

/-- Restoration to the strict presentation leaves the complete original record untouched. -/
theorem strictEquivalence_record (x : Solutions i J extra side a evaluation V) :
    ((strictEquivalence i J extra side a evaluation V).inverse.obj x).fst.obj.fst.fst = x.fst.fst := rfl

end SHIGURE.ConstrainedChanges.NativeConditional
