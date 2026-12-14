import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingFixedChangeGroupoid

/-! # Native coefficient and supported context functors on the fixed Copying changes -/

universe u j h
noncomputable section

namespace SHIGURE.SemanticChanges.NativeCopyingTotalConsumers

open AlgebraicGeometry CategoryTheory Opposite SetTheory CopyingTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type j} [Category.{h} J] (D : ChosenInterpretations.{u} J)
  {K : Signature.{u}} {U V : D.ClosedContextFamily} {R S : Scheme.{u}ᵒᵖ}
  {small : SharedNames D U K} {large : SharedNames D V K}
  {data : SheafStructure K (Scheme.zariskiTopology.over R.unop)}
  {newData : SheafStructure K (Scheme.zariskiTopology.over S.unop)}

/-- Lift an actual native total functor once it is known to retain the
prescribed reduct and horizontal identities and triangles. -/
def FixedTotal.liftFunctor
    (F : TotalCategory (D.copyingModels U R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels V S).toPseudoFunctor')
    (objects : ∀ {A}, HasFixedReduct D small data A → HasFixedReduct D large newData (F.obj A))
    (maps : ∀ {A B} {f : A ⟶ B}, FixedHorizontal D small f → FixedHorizontal D large (F.map f)) :
    FixedTotal D small data ⥤ FixedTotal D large newData where
  obj A := ⟨F.obj A.val, objects A.property⟩
  map f := FixedTotal.homMk (F.map ((FixedTotal.forget D small data).map f))
    (maps (FixedTotal.fixed f))
  map_id A := FixedTotal.hom_ext (F.map_id A.val)
  map_comp f g := FixedTotal.hom_ext (F.map_comp
    ((FixedTotal.forget D small data).map f) ((FixedTotal.forget D small data).map g))

/-- The lifted functor uses the same whole underlying objects and maps. -/
theorem FixedTotal.liftFunctor_forget
    (F : TotalCategory (D.copyingModels U R).toPseudoFunctor' ⥤
      TotalCategory (D.copyingModels V S).toPseudoFunctor')
    (objects : ∀ {A}, HasFixedReduct D small data A → HasFixedReduct D large newData (F.obj A))
    (maps : ∀ {A B} {f : A ⟶ B}, FixedHorizontal D small f → FixedHorizontal D large (F.map f)) :
    FixedTotal.liftFunctor D F objects maps ⋙ FixedTotal.forget D large newData =
      FixedTotal.forget D small data ⋙ F := rfl

/-- The existing coefficient change acts on every actual fixed native arrow
with the original whole shared structure pulled back along the same map. -/
def fixedCoefficientTotal (b : R ⟶ S) (names : SharedNames D U K)
    (data : SheafStructure K (Scheme.zariskiTopology.over R.unop)) :
    FixedTotal D names data ⥤ FixedTotal D names (Copying.restrictStructure b.unop data) :=
  FixedTotal.liftFunctor D (coefficientTotal D U b)
    (fun h => coefficientTotal_fixedReduct D b names h)
    (fun h => ⟨h.1, coefficientTotal_fixesShared D b names h.2⟩)

/-- Project the shared theory triangle for a context inclusion to sorts to transport the fixed
identity condition of Construction 7.5. -/
private theorem contextTriangle_sorts (inside : U ≤ V) (i : J)
    (kept : PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (inside i)))
      (small i) (large i)) :
    (contextInterpretation (inside i)).onSort ∘ (small i).val.onSort = (large i).val.onSort := by
  have triangle : (small i).val.ambientHom ≫ Theory.ofInterpretation (contextInterpretation (inside i)) =
      (large i).val.ambientHom := kept
  have kinds := congrArg Theory.sortMap triangle
  rw [Theory.sortMap_comp, SignatureNames.ambientHom_sortMap, SignatureNames.ambientHom_sortMap] at kinds
  exact kinds

/-- The original context restriction retains the whole fixed reduct when
its inclusions satisfy the shared-name triangles in the actual quotient. -/
theorem contextTotal_fixedReduct_of_triangles (inside : U ≤ V)
    (kept : ∀ i, PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (inside i)))
      (small i) (large i))
    {A : TotalCategory (D.copyingModels V R).toPseudoFunctor'} (hA : HasFixedReduct D large data A) :
    HasFixedReduct D small data ((D.copyingContextModelRestriction inside R).obj A) := by
  rw [D.copyingContextModelRestriction_obj]
  change Copying.restrictDeclarations (small A.base).val
    ((Copying.restrictCopyingPresentation (inside A.base) R.unop).obj A.fiber).obj = data
  rw [← contextInterpretation_copying]
  exact (fixedQuotientEndpoint (kept A.base)
    (⟨A.fiber, hA⟩ : FixedCopyingModel (large A.base) data)).fixed

/-- The actual context functor retains the shared identities using its
original declaration pullback and interchange. -/
theorem contextTotal_fixesShared_of_triangles (inside : U ≤ V)
    (kept : ∀ i, PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (inside i)))
      (small i) (large i))
    {A B : TotalCategory (D.copyingModels V R).toPseudoFunctor'} {f : A ⟶ B}
    (hf : FixesShared D large f) :
    FixesShared D small ((D.copyingContextModelRestriction inside R).map f) := by
  let G := (D.copyingModels U R).toPseudoFunctor'
  let P (i : J) {M N : G.obj ⟨op i⟩} (g : M ⟶ N) : Prop := HasSharedIdentity (small i) g
  have append (i : J) {M N L : G.obj ⟨op i⟩} (g : M ⟶ N) (e : N = L) (hg : P i g) :
      P i (g ≫ eqToHom e) :=
    HasSharedIdentity.comp hg (HasSharedIdentity.of_model_eq e)
  have native := HasSharedIdentity.of_functor_eq (contextChange_pointPullback D inside R A.base)
    (g := f.fiber) (HasSharedIdentity.interpretation (contextTriangle_sorts D inside A.base (kept A.base))
      (show HasSharedIdentity (large A.base) f.fiber from hf))
  exact strictTotalMap_preservesFiber (D.copyingContextChange inside R) P append f
    (contextChange_square D inside R f.base) (contextChange_naturality_eqTransport D inside R f.base) native

/-- A supported declaration context restricts every original fixed change
and comparison whose shared theory triangle the smaller context retains. -/
def fixedContextTotal (inside : U ≤ V)
    (kept : ∀ i, PreservesSharedTheoryTriangle (Theory.ofInterpretation (contextInterpretation (inside i)))
      (small i) (large i))
    (retained : ∀ {i l : J} {v : i ⟶ l}, SharedTheoryArrow D large v → SharedTheoryArrow D small v) :
    FixedTotal D large data ⥤ FixedTotal D small data :=
  FixedTotal.liftFunctor D (D.copyingContextModelRestriction inside R)
    (fun h => contextTotal_fixedReduct_of_triangles D inside kept h)
    (fun h => ⟨retained h.1, contextTotal_fixesShared_of_triangles D inside kept h.2⟩)

/-- Actual native functors act on fixed raw change groupoids through the
whole Arrow functor and the established raw evaluation equivalence. -/
def fixedRawMapAlong (L : FixedTotal D small data ⥤ FixedTotal D large newData) :
    FixedRawGroupoid D small data ⥤ FixedRawGroupoid D large newData :=
  (fixedRawEvaluation D small data ⋙ L.mapArrow.core) ⋙ (fixedRawEquivalence D large newData).inverse

/-- Transport and evaluation commute on all whole original comparisons. -/
def fixedRawMapAlong_evaluation (L : FixedTotal D small data ⥤ FixedTotal D large newData) :
    fixedRawMapAlong D L ⋙ fixedRawEvaluation D large newData ≅
      fixedRawEvaluation D small data ⋙ L.mapArrow.core :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (fixedRawEquivalence D large newData).counitIso ≪≫
    Functor.rightUnitor _

end SHIGURE.SemanticChanges.NativeCopyingTotalConsumers
