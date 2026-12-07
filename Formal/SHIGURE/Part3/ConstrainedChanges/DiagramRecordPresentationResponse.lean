import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramRecordComponentwiseTransport

/-! # Presentation response retaining the independent original records

A semantic equivalence and the specified comparison of fixed diagrams recover
all original fixed-identification records. Record and witness data are unchanged;
the inverse fixed identification is extracted by the actual fully faithful
semantic functor. D1 supplies the equivalence on the actual completions.

Implementation notes: fully faithful transport is proved with abstract category
and functor variables. Public inputs are the semantic equivalence and fixed δ
explicitly stated in Theorem8.12, never a finished completion/record equivalence.
-/

universe c hc a ha b hb j hj k hk j2 hj2 k2 hk2 d hd evu
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

section AbstractFixedRecord
variable {C : Type c} [Groupoid.{hc} C] {A : Type a} [Category.{ha} A]
  {B : Type b} [Category.{hb} B] (Φ : C ⥤ A) (H : A ⥤ B)
  [H.Full] [H.Faithful] (fixed : A) {fixed' : B} (δ : H.obj fixed ≅ fixed')

/-- The original record is fixed; only its specified identification is carried by the actual semantic functor. -/
private def fixedRecordForward : EndpointFiber Φ fixed ⥤ EndpointFiber (Φ ⋙ H) fixed' :=
  endpointFiberMap (C := C) (C' := C) (M := A) (M' := B)
    (F := Φ) (F' := Φ ⋙ H) (show C ⥤ C from 𝟭 C) H
    (show (𝟭 C) ⋙ (Φ ⋙ H) ≅ Φ ⋙ H from Iso.refl _) fixed fixed' δ

/-- Recover the original fixed identification by the inverse of the actual semantic Hom bijection, retaining the same record. -/
private def fixedRecordInverse : EndpointFiber (Φ ⋙ H) fixed' ⥤ EndpointFiber Φ fixed where
  obj x := ⟨x.fst, x.snd, H.preimageIso (x.iso ≪≫ δ.symm)⟩
  map f := endpointFiberHom Φ fixed f.fst (by
    apply H.map_injective
    change H.map (Φ.map f.fst ≫ H.preimage (_ ≫ _)) = H.map (H.preimage (_ ≫ _))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_preimage,
      CategoryTheory.Functor.map_preimage]
    change H.map (Φ.map f.fst) ≫ (_ ≫ δ.inv) = _ ≫ δ.inv
    rw [← CategoryTheory.Category.assoc]
    exact congrArg (fun a => a ≫ δ.inv) (endpointFiber_hom_condition (Φ ⋙ H) fixed' f))
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- The unit recovers the complete original α through the actual fully faithful map and keeps the original record and fixed tag. -/
private def fixedRecordUnit :
    𝟭 (EndpointFiber Φ fixed) ≅ fixedRecordForward Φ H fixed δ ⋙ fixedRecordInverse Φ H fixed δ :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp only [CategoryTheory.Functor.map_id, Iso.refl_hom,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
    apply H.map_injective
    change H.map (H.preimage (((𝟙 _) ≫ (H.map x.iso.hom ≫ δ.hom)) ≫ δ.inv)) = H.map x.iso.hom
    rw [CategoryTheory.Category.id_comp, CategoryTheory.Functor.map_preimage, CategoryTheory.Category.assoc,
      δ.hom_inv_id]
    exact CategoryTheory.Category.comp_id (H.map x.iso.hom))) (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · change f.fst ≫ (𝟙 _) = (𝟙 _) ≫ f.fst
          rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
        · exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd y.snd) _ _)

/-- The counit recovers all of the transported α, keeping both original coordinates literal. -/
private def fixedRecordCounit :
    fixedRecordInverse Φ H fixed δ ⋙ fixedRecordForward Φ H fixed δ ≅ 𝟭 (EndpointFiber (Φ ⋙ H) fixed') :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp only [CategoryTheory.Functor.map_id, Iso.refl_hom,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
    change x.iso.hom = (𝟙 _) ≫ (H.map (H.preimage (x.iso.hom ≫ δ.inv)) ≫ δ.hom)
    rw [CategoryTheory.Category.id_comp, CategoryTheory.Functor.map_preimage, CategoryTheory.Category.assoc,
      δ.inv_hom_id]
    exact (CategoryTheory.Category.comp_id x.iso.hom).symm)) (by
        intro x y f
        apply CategoricalPullback.hom_ext
        · change f.fst ≫ (𝟙 _) = (𝟙 _) ≫ f.fst
          rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
        · exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd y.snd) _ _)

/-- A semantic Hom bijection generates the complete original-record fiber equivalence; the public actual case discharges it from its semantic equivalence. -/
private def fixedRecordEquivalence : EndpointFiber Φ fixed ≌ EndpointFiber (Φ ⋙ H) fixed' :=
  CategoryTheory.Equivalence.mk (fixedRecordForward Φ H fixed δ) (fixedRecordInverse Φ H fixed δ)
    (fixedRecordUnit Φ H fixed δ) (fixedRecordCounit Φ H fixed δ)

end AbstractFixedRecord

/-- Read a native fixed-diagram change before specializing any meaning equivalence or shape square. -/
private theorem diagramChangeFixed_component
    {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
    {A : Type a} [Category.{ha} A] (ι : K ⥤ J) {d d' : K ⥤ A}
    (δ : d ≅ d') (x : DiagramCompletion ι d) (i : K) :
    (fixedIdentification ι d' ((diagramCompletionChangeFixed ι δ).obj x)).hom.app i =
      (fixedIdentification ι d x).hom.app i ≫ δ.hom.app i := rfl

section ActualPresentation
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ Core (J ⥤ A))
  (F : A ≌ B) {fixed' : K ⥤ B} (δ : fixed ⋙ F.functor ≅ fixed')

/-- Meaning change transports the actual original diagram record and every original ordinary edge. -/
def presentationDiagramRecords : C ⥤ Core (J ⥤ B) := records ⋙ diagramMeaningTransport J F.functor

/-- The original records and every fixed identification respond to F and δ by a generated whole equivalence. -/
def originalDiagramRecordPresentationEquivalence :
    OriginalDiagramRecordFiber ι fixed records ≌
      OriginalDiagramRecordFiber ι fixed' (presentationDiagramRecords records F) := by
  let E : Core (K ⥤ A) ≌ Core (K ⥤ B) := (F.congrRight (E := K)).core
  exact fixedRecordEquivalence (records ⋙ diagramRestriction ι) E.functor (Core.mk fixed) (Core.isoMk δ)

/-- Actual completion presentation uses the completed D1 equivalence followed by the generated specified fixed-diagram change. -/
def actualDiagramPresentationEquivalence : DiagramCompletion ι fixed ≌ DiagramCompletion ι fixed' :=
  (diagramCompletionPresentationEquivalence ι fixed F).trans
    (fixedRecordEquivalence (diagramRestriction (A := B) ι) (𝟭 (Core (K ⥤ B)))
      (Core.mk (fixed ⋙ F.functor)) (Core.isoMk δ))

/-- Presentation change retains the original record and all admissibility witnesses in the forward direction. -/
theorem originalDiagramRecordPresentation_record (x : OriginalDiagramRecordFiber ι fixed records) :
    ((originalDiagramRecordPresentationEquivalence ι fixed records F δ).functor.obj x).fst = x.fst := rfl

/-- Its generated inverse also keeps the same independent original record. -/
theorem originalDiagramRecordPresentation_inverse_record
    (x : OriginalDiagramRecordFiber ι fixed' (presentationDiagramRecords records F)) :
    ((originalDiagramRecordPresentationEquivalence ι fixed records F δ).inverse.obj x).fst = x.fst := rfl

/-- All original comparison witnesses γ survive the actual presentation functor literally. -/
theorem originalDiagramRecordPresentation_map_record
    {x y : OriginalDiagramRecordFiber ι fixed records} (γ : x ⟶ y) :
    ((originalDiagramRecordPresentationEquivalence ι fixed records F δ).functor.map γ).fst = γ.fst := rfl

/-- The new original fixed identification is exactly the semantic image of the original α followed by the specified δ. -/
theorem originalDiagramRecordPresentation_identification
    (x : OriginalDiagramRecordFiber ι fixed records) :
    ((originalDiagramRecordPresentationEquivalence ι fixed records F δ).functor.obj x).iso =
      (diagramMeaningTransport K F.functor).mapIso x.iso ≪≫ Core.isoMk δ := by
  apply Iso.ext
  change (𝟙 _) ≫ _ ≫ _ = _
  rw [CategoryTheory.Category.id_comp]
  rfl

/-- The actual completion transported by D1 has the complete original diagram postcomposed with F. -/
theorem actualDiagramPresentation_diagram (x : DiagramCompletion ι fixed) :
    ((actualDiagramPresentationEquivalence ι fixed F δ).functor.obj x).fst.of = x.fst.of ⋙ F.functor := rfl

/-- The actual D1 presentation functor agrees with postcomposition followed by the native specified fixed change. -/
def actualDiagramPresentationNativeComparison :
    (actualDiagramPresentationEquivalence ι fixed F δ).functor ≅
      diagramCompletionPostcompose ι fixed F.functor ⋙ diagramCompletionChangeFixed ι δ :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp only [CategoryTheory.Functor.map_id, Iso.refl_hom,
      CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
    change _ ≫ _ = (𝟙 _) ≫ (_ ≫ _)
    exact (CategoryTheory.Category.id_comp _).symm)) (by
      intro x y γ
      apply CategoricalPullback.hom_ext
      · apply Core.hom_ext
        ext i
        change F.functor.map (γ.fst.iso.hom.app i) ≫ (𝟙 _) =
          (𝟙 _) ≫ F.functor.map (γ.fst.iso.hom.app i)
        rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
      · exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd y.snd) _ _)

/-- Identity presentation is the existing D1 postcomposition unit, after its actual fixed comparison. -/
def actualDiagramPresentationIdentity :
    (actualDiagramPresentationEquivalence ι fixed (CategoryTheory.Equivalence.refl (C := A))
      (Functor.rightUnitor fixed)).functor ≅ 𝟭 (DiagramCompletion ι fixed) :=
  actualDiagramPresentationNativeComparison ι fixed (CategoryTheory.Equivalence.refl (C := A))
    (Functor.rightUnitor fixed) ≪≫ diagramCompletionPostcomposeId ι fixed

variable {D : Type d} [Category.{hd} D] (G : B ≌ D) {fixed'' : K ⥤ D}
  (ε : fixed' ⋙ G.functor ≅ fixed'')

/-- Compose the specified fixed-diagram comparisons using the actual meaning functor and its associator. -/
def presentationCompositeFixedComparison : fixed ⋙ (F.trans G).functor ≅ fixed'' :=
  (Functor.associator fixed F.functor G.functor).symm ≪≫
    Functor.isoWhiskerRight δ G.functor ≪≫ ε

/-- The existing D1 composite comparison extends to the original specified δ and ε on every fixed component. -/
private def nativeDiagramPresentationComposition :
    (diagramCompletionPostcompose ι fixed F.functor ⋙ diagramCompletionChangeFixed ι δ) ⋙
        (diagramCompletionPostcompose ι fixed' G.functor ⋙ diagramCompletionChangeFixed ι ε) ≅
      diagramCompletionPostcompose ι fixed (F.trans G).functor ⋙
        diagramCompletionChangeFixed ι (presentationCompositeFixedComparison fixed F δ G ε) :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    ((diagramCompletionUnderlying ι (fixed ⋙ (F.functor ⋙ G.functor))).mapIso
      ((diagramCompletionPostcomposeComp ι fixed F.functor G.functor).app x)) (Iso.refl _) (by
        simp only [CategoryTheory.Functor.map_id, Iso.refl_hom]
        apply Core.hom_ext
        ext i
        change (𝟙 _) ≫ (fixedIdentification ι fixed''
          ((diagramCompletionPostcompose ι fixed (F.trans G).functor ⋙
            diagramCompletionChangeFixed ι (presentationCompositeFixedComparison fixed F δ G ε)).obj x)).hom.app i =
          (fixedIdentification ι fixed''
            (((diagramCompletionPostcompose ι fixed F.functor ⋙ diagramCompletionChangeFixed ι δ) ⋙
              (diagramCompletionPostcompose ι fixed' G.functor ⋙ diagramCompletionChangeFixed ι ε)).obj x)).hom.app i ≫ (𝟙 _)
        simp only [CategoryTheory.Functor.comp_obj]
        rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
          diagramChangeFixed_component, diagramCompletionPostcompose_fixed,
          diagramChangeFixed_component, diagramCompletionPostcompose_fixed,
          diagramChangeFixed_component, diagramCompletionPostcompose_fixed]
        change G.functor.map (F.functor.map (x.iso.hom.iso.hom.app i)) ≫
            ((𝟙 _) ≫ (G.functor.map (δ.hom.app i) ≫ ε.hom.app i)) =
          G.functor.map (F.functor.map (x.iso.hom.iso.hom.app i) ≫ δ.hom.app i) ≫ ε.hom.app i
        simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Category.id_comp,
          CategoryTheory.Category.assoc])) (by
          intro x y γ
          apply CategoricalPullback.hom_ext
          · apply Core.hom_ext
            ext i
            change G.functor.map (F.functor.map (γ.fst.iso.hom.app i)) ≫ (𝟙 _) =
              (𝟙 _) ≫ G.functor.map (F.functor.map (γ.fst.iso.hom.app i))
            rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
          · exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd y.snd) _ _)

/-- Actual presentation equivalences preserve composition, including both original specified fixed-diagram comparisons. -/
def actualDiagramPresentationComposition :
    (actualDiagramPresentationEquivalence ι fixed F δ).functor ⋙
        (actualDiagramPresentationEquivalence ι fixed' G ε).functor ≅
      (actualDiagramPresentationEquivalence ι fixed (F.trans G)
        (presentationCompositeFixedComparison fixed F δ G ε)).functor :=
  Functor.isoWhiskerRight (actualDiagramPresentationNativeComparison ι fixed F δ)
      (actualDiagramPresentationEquivalence ι fixed' G ε).functor ≪≫
    Functor.isoWhiskerLeft (diagramCompletionPostcompose ι fixed F.functor ⋙ diagramCompletionChangeFixed ι δ)
      (actualDiagramPresentationNativeComparison ι fixed' G ε) ≪≫
    nativeDiagramPresentationComposition ι fixed F δ G ε ≪≫
    (actualDiagramPresentationNativeComparison ι fixed (F.trans G)
      (presentationCompositeFixedComparison fixed F δ G ε)).symm

end ActualPresentation

section ShapeResponse
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {J' : Type j2} [Category.{hj2} J'] {K' : Type k2} [Category.{hk2} K']
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  (ι : K ⥤ J) (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L)
  {fixed fixed' : K ⥤ A} (δ : fixed ≅ fixed')

/-- The specified fixed-diagram change commutes with the actual D1 shape square, on all objects and comparisons. -/
def diagramShapeFixedChangeComparison :
    diagramCompletionShapeRestriction ι ι' L l e fixed ⋙
        diagramCompletionChangeFixed ι' (Functor.isoWhiskerLeft l δ) ≅
      diagramCompletionChangeFixed ι δ ⋙ diagramCompletionShapeRestriction ι ι' L l e fixed' :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp only [CategoryTheory.Functor.map_id, Iso.refl_hom]
    apply Core.hom_ext
    ext i
    change (𝟙 _) ≫ (fixedIdentification ι' (l ⋙ fixed')
        ((diagramCompletionChangeFixed ι δ ⋙ diagramCompletionShapeRestriction ι ι' L l e fixed').obj x)).hom.app i =
      (fixedIdentification ι' (l ⋙ fixed')
        ((diagramCompletionShapeRestriction ι ι' L l e fixed ⋙
          diagramCompletionChangeFixed ι' (Functor.isoWhiskerLeft l δ)).obj x)).hom.app i ≫ (𝟙 _)
    simp only [CategoryTheory.Functor.comp_obj]
    rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
      diagramCompletionShapeRestriction_fixed, diagramChangeFixed_component,
      diagramChangeFixed_component, diagramCompletionShapeRestriction_fixed]
    change x.fst.of.map (e.inv.app i) ≫
        (x.iso.hom.iso.hom.app (l.obj i) ≫ δ.hom.app (l.obj i)) =
      (x.fst.of.map (e.inv.app i) ≫ x.iso.hom.iso.hom.app (l.obj i)) ≫ δ.hom.app (l.obj i)
    exact (CategoryTheory.Category.assoc _ _ _).symm)) (by
      intro x y γ
      apply CategoricalPullback.hom_ext
      · apply Core.hom_ext
        ext i
        change γ.fst.iso.hom.app (L.obj i) ≫ (𝟙 _) = (𝟙 _) ≫ γ.fst.iso.hom.app (L.obj i)
        rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
      · exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd y.snd) _ _)

variable (fixed : K ⥤ A) (F : A ≌ B) {target : K ⥤ B} (δ' : fixed ⋙ F.functor ≅ target)

/-- Meaning-presentation change and shape restriction use the same actual D1 shape/meaning comparison and transported fixed δ. -/
def actualDiagramPresentationShapeComparison :
    ((diagramCompletionShapeRestriction ι ι' L l e fixed ⋙
        diagramCompletionPostcompose ι' (l ⋙ fixed) F.functor) ⋙
        diagramCompletionChangeFixed ι' (Functor.associator l fixed F.functor)) ⋙
        diagramCompletionChangeFixed ι' (Functor.isoWhiskerLeft l δ') ≅
      diagramCompletionPostcompose ι fixed F.functor ⋙
        (diagramCompletionChangeFixed ι δ' ⋙ diagramCompletionShapeRestriction ι ι' L l e target) :=
  Functor.isoWhiskerRight (diagramCompletionShapePostcompose ι ι' L l e fixed F.functor)
      (diagramCompletionChangeFixed ι' (Functor.isoWhiskerLeft l δ')) ≪≫
    Functor.associator (diagramCompletionPostcompose ι fixed F.functor)
      (diagramCompletionShapeRestriction ι ι' L l e (fixed ⋙ F.functor))
      (diagramCompletionChangeFixed ι' (Functor.isoWhiskerLeft l δ')) ≪≫
    Functor.isoWhiskerLeft (diagramCompletionPostcompose ι fixed F.functor)
      (diagramShapeFixedChangeComparison ι ι' L l e δ')

end ShapeResponse

section EvaluatedResponse
attribute [local instance] strictExpandedDiagramRecordsGroupoid
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  {C : Type c} [Groupoid.{hc} C]
  (ι : K ⥤ J) (fixed : K ⥤ A) (records : C ⥤ Core (J ⥤ A))
  (F : A ≌ B) {fixed' : K ⥤ B} (δ : fixed ⋙ F.functor ≅ fixed')
  {E : Type evu} (evaluation : OriginalDiagramRecordFiber ι fixed records ⥤ Discrete E) (V : Set E)

/-- The actual original evaluation is transported by the generated inverse record equivalence, retaining its α dependence. -/
def presentationDiagramRecordEvaluation :
    OriginalDiagramRecordFiber ι fixed' (presentationDiagramRecords records F) ⥤ Discrete E :=
  (originalDiagramRecordPresentationEquivalence ι fixed records F δ).inverse ⋙ evaluation

/-- The transported evaluation is compared to the original by the generated original-record unit, not an extra compatibility premise. -/
def presentationDiagramRecordEvaluationComparison :
    (originalDiagramRecordPresentationEquivalence ι fixed records F δ).functor ⋙
        presentationDiagramRecordEvaluation ι fixed records F δ evaluation ≅ evaluation :=
  (Functor.associator (originalDiagramRecordPresentationEquivalence ι fixed records F δ).functor
      (originalDiagramRecordPresentationEquivalence ι fixed records F δ).inverse evaluation).symm ≪≫
    Functor.isoWhiskerRight (originalDiagramRecordPresentationEquivalence ι fixed records F δ).unitIso.symm evaluation ≪≫
    Functor.leftUnitor evaluation

/-- Every independent evaluated original record and its subset witness respond to the actual semantic presentation. -/
def originalEvaluatedDiagramPresentationEquivalence :
    EvaluatedFiber evaluation V ≌
      EvaluatedFiber (presentationDiagramRecordEvaluation ι fixed records F δ evaluation) V :=
  (evaluatedPresentation (originalDiagramRecordPresentationEquivalence ι fixed records F δ).symm evaluation V).symm

variable (hinj : Function.Injective ι.obj)

/-- Original H/V records respond to presentation change through the two generated strictifications and the original evaluated-record equivalence. -/
def strictEvaluatedDiagramPresentationEquivalence :
    EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙
      expandedDiagramEvaluation ι fixed records evaluation) V ≌
    EvaluatedFiber ((IsStrictExpandedDiagram ι fixed' (presentationDiagramRecords records F)).ι ⋙
      expandedDiagramEvaluation ι fixed' (presentationDiagramRecords records F)
        (presentationDiagramRecordEvaluation ι fixed records F δ evaluation)) V :=
  (originalEvaluatedDiagramStrictificationEquivalence ι fixed records hinj evaluation V).trans
    ((originalEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V).trans
      (originalEvaluatedDiagramStrictificationEquivalence ι fixed' (presentationDiagramRecords records F) hinj
        (presentationDiagramRecordEvaluation ι fixed records F δ evaluation) V).symm)

/-- The same complete original record, including every H witness, survives presentation response. -/
theorem strictEvaluatedDiagramPresentation_record
    (x : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙
      expandedDiagramEvaluation ι fixed records evaluation) V) :
    ((strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).functor.obj x).fst.obj.fst =
      x.fst.obj.fst := rfl

/-- Both the original V value and the complete membership witness are retained literally. -/
theorem strictEvaluatedDiagramPresentation_witness
    (x : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙
      expandedDiagramEvaluation ι fixed records evaluation) V) :
    ((strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).functor.obj x).snd = x.snd := rfl

/-- All original witness comparisons γ are preserved despite the change of actual semantic presentation. -/
theorem strictEvaluatedDiagramPresentation_map_record
    {x y : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙
      expandedDiagramEvaluation ι fixed records evaluation) V} (γ : x ⟶ y) :
    ((strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).functor.map γ).fst.hom.fst =
      γ.fst.hom.fst := by
  change (𝟙 _) ≫ γ.fst.hom.fst ≫ (𝟙 _) = γ.fst.hom.fst
  rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

/-- Presentation response recovers every complete H/V comparison through the constructed equivalence. -/
def strictEvaluatedDiagramPresentationHomEquiv
    (x y : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙
      expandedDiagramEvaluation ι fixed records evaluation) V) :
    (x ⟶ y) ≃
      ((strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).functor.obj x ⟶
        (strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).functor.obj y) :=
  (strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).fullyFaithfulFunctor.homEquiv

/-- The whole original H/V comparison is returned by the first inverse direction. -/
theorem strictEvaluatedDiagramPresentationHomEquiv_left_inverse
    {x y : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙
      expandedDiagramEvaluation ι fixed records evaluation) V} (γ : x ⟶ y) :
    (strictEvaluatedDiagramPresentationHomEquiv ι fixed records F δ evaluation V hinj x y).symm
      (strictEvaluatedDiagramPresentationHomEquiv ι fixed records F δ evaluation V hinj x y γ) = γ :=
  (strictEvaluatedDiagramPresentationHomEquiv ι fixed records F δ evaluation V hinj x y).symm_apply_apply γ

/-- Every complete transported H/V comparison is returned in the opposite inverse direction. -/
theorem strictEvaluatedDiagramPresentationHomEquiv_right_inverse
    {x y : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed records).ι ⋙
      expandedDiagramEvaluation ι fixed records evaluation) V}
    (γ : (strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).functor.obj x ⟶
      (strictEvaluatedDiagramPresentationEquivalence ι fixed records F δ evaluation V hinj).functor.obj y) :
    strictEvaluatedDiagramPresentationHomEquiv ι fixed records F δ evaluation V hinj x y
      ((strictEvaluatedDiagramPresentationHomEquiv ι fixed records F δ evaluation V hinj x y).symm γ) = γ :=
  (strictEvaluatedDiagramPresentationHomEquiv ι fixed records F δ evaluation V hinj x y).apply_symm_apply γ

end EvaluatedResponse
end SHIGURE.ConstrainedChanges
