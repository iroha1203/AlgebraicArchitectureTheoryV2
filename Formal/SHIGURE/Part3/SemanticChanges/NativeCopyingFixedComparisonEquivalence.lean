import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedEndpointIsoEquivalence

/-! # Fixed mixed comparisons and the actual copying arrow isomorphisms -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J) {K : Signature.{u}}
  {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
  (names : SharedNames D U K)
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {A B A' B' : TotalCategory (D.copyingModels U R).toPseudoFunctor'}
  (hA : HasFixedReduct D names data A) (hB : HasFixedReduct D names data B)
  (hA' : HasFixedReduct D names data A') (hB' : HasFixedReduct D names data B')

/-- Read the two independent fixed native isomorphisms as their whole original
theory and state isomorphism data. -/
def fixedComparisonData (endpoints :
    FixedEndpointIso D names hA hA' × FixedEndpointIso D names hB hB') :
    TotalComparisonData (D.copyingModels U R).toPseudoFunctor' A B A' B' :=
  ⟨((fixedEndpointIsoEquiv D names hA hA') endpoints.1).val,
    ((fixedEndpointIsoEquiv D names hB hB') endpoints.2).val⟩

/-- The two independent fixed endpoint comparisons satisfy the original
theory square and the original state square with its actual κ. -/
def FixedNativeComparison (f : A ⟶ B) (g : A' ⟶ B') :=
  {endpoints : FixedEndpointIso D names hA hA' × FixedEndpointIso D names hB hB' //
    (fixedComparisonData D names hA hB hA' hB' endpoints).Square f g}

/-- Test the shared quotient theory triangle and shared state identity at each
independent original endpoint of a comparison. -/
def AllEndpointsFixShared {f : A ⟶ B} {g : A' ⟶ B'}
    (c : TotalComparison (D.copyingModels U R).toPseudoFunctor' f g) : Prop :=
  EndpointFixesShared D names c.val.source ∧ EndpointFixesShared D names c.val.target

/-- The all-endpoint condition implies the shared-identity test on the whole
comparison, used by the native context and coefficient functors. -/
theorem AllEndpointsFixShared.comparisonFixesShared {f : A ⟶ B} {g : A' ⟶ B'}
    {c : TotalComparison (D.copyingModels U R).toPseudoFunctor' f g}
    (fixed : AllEndpointsFixShared D names c) : ComparisonFixesShared D names c :=
  ⟨fixed.1.2, fixed.2.2⟩

/-- The original square can be formed and read back between any two
independently chosen theory isomorphisms and actual fixed native state isomorphisms. -/
def fixedNativeComparisonEquiv (f : A ⟶ B) (g : A' ⟶ B') :
    FixedNativeComparison D names hA hB hA' hB' f g ≃
      {c : TotalComparison (D.copyingModels U R).toPseudoFunctor' f g //
        AllEndpointsFixShared D names c} where
  toFun raw := ⟨⟨fixedComparisonData D names hA hB hA' hB' raw.val, raw.property⟩,
    ((fixedEndpointIsoEquiv D names hA hA') raw.val.1).property,
    ((fixedEndpointIsoEquiv D names hB hB') raw.val.2).property⟩
  invFun c := by
    let source := (fixedEndpointIsoEquiv D names hA hA').symm ⟨c.val.val.source, c.property.1⟩
    let target := (fixedEndpointIsoEquiv D names hB hB').symm ⟨c.val.val.target, c.property.2⟩
    have restored : fixedComparisonData D names hA hB hA' hB' (source, target) = c.val.val := by
      apply TotalComparisonData.ext
      · exact congrArg Subtype.val ((fixedEndpointIsoEquiv D names hA hA').apply_symm_apply
          ⟨c.val.val.source, c.property.1⟩)
      · exact congrArg Subtype.val ((fixedEndpointIsoEquiv D names hB hB').apply_symm_apply
          ⟨c.val.val.target, c.property.2⟩)
    exact ⟨(source, target), by rw [restored]; exact c.val.property⟩
  left_inv raw := by
    apply Subtype.ext
    exact Prod.ext ((fixedEndpointIsoEquiv D names hA hA').symm_apply_apply raw.val.1)
      ((fixedEndpointIsoEquiv D names hB hB').symm_apply_apply raw.val.2)
  right_inv c := by
    apply Subtype.ext
    apply TotalComparison.ext
    apply TotalComparisonData.ext
    · exact congrArg Subtype.val ((fixedEndpointIsoEquiv D names hA hA').apply_symm_apply
        ⟨c.val.val.source, c.property.1⟩)
    · exact congrArg Subtype.val ((fixedEndpointIsoEquiv D names hB hB').apply_symm_apply
        ⟨c.val.val.target, c.property.2⟩)

/-- The fixed mixed comparisons classify every original arrow-category
isomorphism retaining the shared names and state identities at both endpoints. -/
def fixedNativeComparisonArrowIsoEquiv (f : A ⟶ B) (g : A' ⟶ B') :
    FixedNativeComparison D names hA hB hA' hB' f g ≃
      {e : Arrow.mk f ≅ Arrow.mk g //
        AllEndpointsFixShared D names (TotalComparison.ofArrowIso e)} :=
  (fixedNativeComparisonEquiv D names hA hB hA' hB' f g).trans
    ((totalComparisonArrowIsoEquiv (D.copyingModels U R).toPseudoFunctor' f g).subtypeEquiv
      (fun c => by
        change AllEndpointsFixShared D names c ↔
          AllEndpointsFixShared D names (TotalComparison.ofArrowIso c.toArrowIso)
        rw [TotalComparison.ofArrowIso_toArrowIso]))

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
