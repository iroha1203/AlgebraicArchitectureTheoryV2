import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedContextStateTransport

/-! # Fixed copying endpoints and all original comparisons -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory DeclarationContext
open CopyingTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}}

/-- Prescribed shared data live on the actual native total object. -/
def HasFixedReduct {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
    (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop))
    (A : TotalCategory (D.copyingModels U R).toPseudoFunctor') : Prop :=
  Copying.restrictDeclarations (names A.base).val A.fiber.obj = data

/-- The native coefficient image has the restriction of the very same prescribed structure. -/
theorem coefficientTotal_fixedReduct {U : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
    (b : R ⟶ S) (names : SharedNames D U K)
    {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {A : TotalCategory (D.copyingModels U R).toPseudoFunctor'}
    (hA : HasFixedReduct D names data A) :
    HasFixedReduct D names (Copying.restrictStructure b.unop data)
      ((coefficientTotal D U b).obj A) :=
  (FixedCopyingModel.coefficientEndpoint b.unop
    (⟨A.fiber, hA⟩ : FixedCopyingModel (names A.base) data)).fixed

/-- The supported context image has the very same prescribed shared structure. -/
theorem contextTotal_fixedReduct {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R : Scheme.{u}ᵒᵖ}
    (small : SharedNames D U K) (large : SharedNames D V K)
    (kept : ∀ i : J, LiteralSharedSyntax (SetTheory.contextInterpretation (inside i)) (small i) (large i))
    {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {A : TotalCategory (D.copyingModels V R).toPseudoFunctor'}
    (hA : HasFixedReduct D large data A) :
    HasFixedReduct D small data ((D.copyingContextModelRestriction inside R).obj A) := by
  rw [D.copyingContextModelRestriction_obj]
  exact (CopyingTheory.fixedDeclarationEndpoint (inside A.base) (kept A.base)
    (⟨A.fiber, hA⟩ : FixedCopyingModel (large A.base) data)).fixed

/-- Read every native total state as the actual fixed Hom between the prescribed
independently lawful endpoints, using the literal shared translation. -/
def fixedTotalState {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
    (names : SharedNames D U K)
    {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'} (f : A ⟶ B)
    (kept : LiteralSharedSyntax (U.property.representative f.base).restrictedInterpretation
      (names A.base) (names B.base))
    (hA : HasFixedReduct D names data A) (hB : HasFixedReduct D names data B)
    (hf : FixesShared D names f) :
    FixedCopyingModel.Hom (⟨A.fiber, hA⟩ : FixedCopyingModel (names A.base) data)
      (kept.fixedEndpoint (⟨B.fiber, hB⟩ : FixedCopyingModel (names B.base) data)) :=
  let A' : FixedCopyingModel (names A.base) data := ⟨A.fiber, hA⟩
  let B' : FixedCopyingModel (names A.base) data := kept.fixedEndpoint ⟨B.fiber, hB⟩
  FixedCopyingModel.Hom.mk f.fiber ((HasSharedIdentity.iff_fixes A' B' f.fiber).mp hf)

/-- Read the original raw primitive family from the fixed native total state. -/
def fixedRawState {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
    (names : SharedNames D U K)
    {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'} (f : A ⟶ B)
    (kept : LiteralSharedSyntax (U.property.representative f.base).restrictedInterpretation
      (names A.base) (names B.base))
    (hA : HasFixedReduct D names data A) (hB : HasFixedReduct D names data B)
    (hf : FixesShared D names f) :
    FixedPrimitiveModelMap (U.property.representative f.base).restrictedInterpretation
      (names A.base) data ⟨A.fiber, hA⟩ B.fiber (kept.fixed_pullback ⟨B.fiber, hB⟩) :=
  (fixedPrimitiveHomEquiv _ _ _ _ _ _).symm (fixedTotalState D names f kept hA hB hf)

/-- Evaluation of the entire recovered raw family returns the actual total state. -/
theorem fixedRawState_whole {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
    (names : SharedNames D U K)
    {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'} (f : A ⟶ B)
    (kept : LiteralSharedSyntax (U.property.representative f.base).restrictedInterpretation
      (names A.base) (names B.base))
    (hA : HasFixedReduct D names data A) (hB : HasFixedReduct D names data B)
    (hf : FixesShared D names f) :
    (fixedRawState D names f kept hA hB hf).val.toModelHom = f.fiber :=
  CopyingTheory.PrimitiveModelMap.toModelHom_ofModelHom
    (i := (U.property.representative f.base).restrictedInterpretation)
    (A := A.fiber) (B := B.fiber) f.fiber

/-- Read a comparison's independent original state isomorphism as an isomorphism
of the actual fixed copying models. Its inverse is the original native inverse. -/
def fixedTotalStateIso {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
    (names : SharedNames D U K)
    {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
    {A B : TotalCategory (D.copyingModels U R).toPseudoFunctor'}
    (e : TotalEndpointIso (D.copyingModels U R).toPseudoFunctor' A B)
    (kept : LiteralSharedSyntax (U.property.representative e.theoryIso.hom).restrictedInterpretation
      (names A.base) (names B.base))
    (hA : HasFixedReduct D names data A) (hB : HasFixedReduct D names data B)
    (he : FixesShared D names e.toHom) :
    (⟨A.fiber, hA⟩ : FixedCopyingModel (names A.base) data) ≅
      kept.fixedEndpoint (⟨B.fiber, hB⟩ : FixedCopyingModel (names B.base) data) :=
  let A' : FixedCopyingModel (names A.base) data := ⟨A.fiber, hA⟩
  let B' : FixedCopyingModel (names A.base) data := kept.fixedEndpoint ⟨B.fiber, hB⟩
  kept.fixedStateIso e.stateIso ((HasSharedIdentity.iff_fixes A' B' e.stateIso.hom).mp he)

/-- Both independent endpoint maps of an original comparison carry the shared identity. -/
def ComparisonFixesShared {U : D.ClosedContextFamily} {R : Scheme.{u}ᵒᵖ}
    (names : SharedNames D U K)
    {A B A' B' : TotalCategory (D.copyingModels U R).toPseudoFunctor'}
    {f : A ⟶ B} {g : A' ⟶ B'}
    (c : TotalComparison (D.copyingModels U R).toPseudoFunctor' f g) : Prop :=
  FixesShared D names c.toArrowIso.hom.left ∧ FixesShared D names c.toArrowIso.hom.right

/-- The actual coefficient image of the original α,β,κ comparison keeps both
named shared identities. The result uses the recovered native comparison. -/
theorem coefficient_mapComparison_fixesShared {U : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
    (b : R ⟶ S) (names : SharedNames D U K)
    {A B A' B' : TotalCategory (D.copyingModels U R).toPseudoFunctor'}
    {f : A ⟶ B} {g : A' ⟶ B'}
    (c : TotalComparison (D.copyingModels U R).toPseudoFunctor' f g)
    (hc : ComparisonFixesShared D names c) :
    ComparisonFixesShared D names
      (TotalComparison.ofArrowIso ((coefficientTotal D U b).mapArrow.mapIso c.toArrowIso)) := by
  unfold ComparisonFixesShared at hc ⊢
  rw [TotalComparison.toArrowIso_ofArrowIso]
  exact ⟨coefficientTotal_fixesShared D b names hc.1,
    coefficientTotal_fixesShared D b names hc.2⟩

/-- The actual context image of every original comparison keeps both
shared identities on the retained native theory and state components. -/
theorem context_mapComparison_fixesShared {U V : D.ClosedContextFamily} (inside : U ≤ V)
    {R : Scheme.{u}ᵒᵖ}
    (small : SharedNames D U K) (large : SharedNames D V K)
    (kept : ∀ i : J, LiteralSharedSyntax (SetTheory.contextInterpretation (inside i)) (small i) (large i))
    {A B A' B' : TotalCategory (D.copyingModels V R).toPseudoFunctor'}
    {f : A ⟶ B} {g : A' ⟶ B'}
    (c : TotalComparison (D.copyingModels V R).toPseudoFunctor' f g)
    (hc : ComparisonFixesShared D large c) :
    ComparisonFixesShared D small
      (TotalComparison.ofArrowIso ((D.copyingContextModelRestriction inside R).mapArrow.mapIso c.toArrowIso)) := by
  unfold ComparisonFixesShared at hc ⊢
  rw [TotalComparison.toArrowIso_ofArrowIso]
  exact ⟨contextTotal_fixesShared D inside small large kept hc.1,
    contextTotal_fixesShared D inside small large kept hc.2⟩

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
