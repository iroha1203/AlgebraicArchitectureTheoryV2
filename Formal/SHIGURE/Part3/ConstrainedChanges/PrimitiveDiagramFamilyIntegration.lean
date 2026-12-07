import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramRecordPresentationResponse
import Formal.SHIGURE.Part3.ConstrainedChanges.NativePrimitiveFixedDiagramExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramDataExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveOutputRuleFamily

/-! # Original primitive diagrams in the evaluated record construction

Theorem 8.12 and the last paragraph of §8.3 use the D2 original vertices,
theory translations and state maps as records for the D3 construction. Fixed
identifications occur once, in the outer original-record fiber. All original
identity/composition equations are separate properties of these records.

Implementation notes: the induced category uses the entire independent
functor-category core as its target. Its explicit reader is D2's component
reader. This avoids storing a second fixed α in each record. The D2 original
completion comparison classifier is used below to read every λ, state and
fixed κ-square of the outer fiber, rather than only its underlying Hom.
-/

universe j hj k hk b hb w hw a ha r evu
universe j' hj' k' hk' b' hb' w' hw'
universe cb hcb cc hcc cm hcm
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory SemanticChanges Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans
attribute [local instance] strictExpandedDiagramRecordsGroupoid

section OriginalTotal
variable {J : Type j} [Category.{hj} J]
  {B : Type b} [Category.{hb} B] (F : TheorySemantics.{b,hb,w,hw} B)

/-- Theorem 8.12's original η/κ equations, separated from the independent vertex and edge data. -/
structure PrimitiveDiagramRecordLaws (D : PrimitiveTotalDiagramData (J := J) F) : Prop where
  /-- All original quotient-theory identity and composition equations. -/
  base : D.BaseLaws
  /-- All original state equations, with the original unit, compositor and dependent transports. -/
  state : D.StateLaws base

/-- Evaluate lawful original primitive data without introducing any fixed identification. -/
def primitiveDiagramRecordEval
    (D : {D : PrimitiveTotalDiagramData (J := J) F // PrimitiveDiagramRecordLaws F D}) :
    Core (J ⥤ TotalCategory F) := Core.mk (D.val.toFunctor D.property.base D.property.state)

/-- Original primitive records retain every actual whole-diagram comparison. -/
abbrev PrimitiveDiagramRecords := InducedCategory (Core (J ⥤ TotalCategory F)) (primitiveDiagramRecordEval F)

/-- The record functor generates every whole ordinary edge from its original theory and state. -/
def primitiveDiagramRecords : PrimitiveDiagramRecords (J := J) F ⥤ Core (J ⥤ TotalCategory F) :=
  inducedFunctor (primitiveDiagramRecordEval F)

/-- Read all original theory and state components of an arbitrary independent semantic diagram. -/
def readPrimitiveDiagramRecord (D : Core (J ⥤ TotalCategory F)) : PrimitiveDiagramRecords (J := J) F :=
  ⟨readPrimitiveTotalDiagram F D.of,
    ⟨readPrimitiveTotalDiagram_baseLaws F D.of, readPrimitiveTotalDiagram_stateLaws F D.of⟩⟩

/-- D2's complete component reader restores the entire independently given semantic diagram. -/
theorem primitiveDiagramRecordEval_read (D : Core (J ⥤ TotalCategory F)) :
    primitiveDiagramRecordEval F (readPrimitiveDiagramRecord F D) = D := rfl

/-- The original-data evaluation equivalence is generated from D2's reader, rather than supplied as input. -/
def primitiveDiagramRecordEquivalence : PrimitiveDiagramRecords (J := J) F ≌ Core (J ⥤ TotalCategory F) :=
  inducedDiagramRecoveryEquivalence (primitiveDiagramRecordEval F) (readPrimitiveDiagramRecord F)
    (fun D => eqToIso (primitiveDiagramRecordEval_read F D))

variable {K : Type k} [Category.{hk} K] (ι : K ⥤ J) (fixed : K ⥤ TotalCategory F)

/-- Split a D2 original completion into its original α-free record and its one outer fixed identification. -/
def primitiveCompletionOriginalRecord (D : PrimitiveTotalCompletion F ι fixed) :
    OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F) :=
  ⟨⟨D.val.diagram, ⟨D.property.base, D.property.state⟩⟩,
    (lawfulPrimitiveTotalCompletionEval F ι fixed D).snd,
    (lawfulPrimitiveTotalCompletionEval F ι fixed D).iso⟩

/-- Splitting a completion retains its entire independent theory/model/H record literally. -/
theorem primitiveCompletionOriginalRecord_diagram (D : PrimitiveTotalCompletion F ι fixed) :
    (primitiveCompletionOriginalRecord F ι fixed D).fst.val = D.val.diagram := rfl

/-- All original fixed theory/state components are retained before any normalization or strict replacement. -/
theorem primitiveCompletionOriginalRecord_fixed (D : PrimitiveTotalCompletion F ι fixed) (q : K) :
    ((primitiveCompletionOriginalRecord F ι fixed D).iso.hom.iso.app q).hom = (D.val.fixedIso q).toHom := rfl

/-- Read every outer α as its original theory isomorphism and original-fiber state isomorphism. -/
def primitiveOriginalRecordCompletion
    (x : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)) :
    PrimitiveTotalCompletion F ι fixed :=
  ⟨⟨x.fst.val, fun q => TotalEndpointIso.ofIso (x.iso.hom.iso.app q)⟩,
    ⟨x.fst.property.base, x.fst.property.state, by
      intro q s f
      apply (TotalComparisonData.square_iff _ _ _).2
      simpa only [totalEndpointIso_ofIso_toHom] using (x.iso.hom.iso.hom.naturality f).symm⟩⟩

/-- Packing an original outer fiber restores its whole primitive diagram, not only its evaluated vertices. -/
theorem primitiveOriginalRecordCompletion_diagram
    (x : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)) :
    (primitiveOriginalRecordCompletion F ι fixed x).val.diagram = x.fst.val := rfl

/-- Every original outer α component is restored as a complete total isomorphism by D2's endpoint reader. -/
theorem primitiveOriginalRecordCompletion_fixed
    (x : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)) (q : K) :
    ((primitiveOriginalRecordCompletion F ι fixed x).val.fixedIso q).toIso = x.iso.hom.iso.app q :=
  TotalEndpointIso.toIso_ofIso _

/-- Splitting and packing retains every independent original fixed theory and state isomorphism. -/
theorem primitiveOriginalRecordCompletion_split_fixed (D : PrimitiveTotalCompletion F ι fixed) (q : K) :
    (primitiveOriginalRecordCompletion F ι fixed (primitiveCompletionOriginalRecord F ι fixed D)).val.fixedIso q =
      D.val.fixedIso q := TotalEndpointIso.ofIso_toIso _

/-- The original outer fiber comparison reads into D2's entire actual completion Hom. -/
def primitiveOriginalRecordHom
    {x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)} (f : x ⟶ y) :
    lawfulPrimitiveTotalCompletionEval F ι fixed (primitiveOriginalRecordCompletion F ι fixed x) ⟶
      lawfulPrimitiveTotalCompletionEval F ι fixed (primitiveOriginalRecordCompletion F ι fixed y) :=
  ⟨f.fst.hom, f.snd, by
    apply Core.hom_ext
    apply NatTrans.ext
    funext q
    have h := congrArg (fun g => g.iso.hom.app q)
      (endpointFiber_hom_condition (primitiveDiagramRecords F ⋙ diagramRestriction ι) (Core.mk fixed) f)
    change f.fst.hom.iso.hom.app (ι.obj q) ≫
        (TotalEndpointIso.ofIso (y.iso.hom.iso.app q)).toHom =
      (TotalEndpointIso.ofIso (x.iso.hom.iso.app q)).toHom ≫ 𝟙 _
    rw [totalEndpointIso_ofIso_toHom, totalEndpointIso_ofIso_toHom, Category.comp_id]
    change f.fst.hom.iso.hom.app (ι.obj q) ≫ y.iso.hom.iso.hom.app q = x.iso.hom.iso.hom.app q at h
    exact h⟩

/-- D2's independent classifier supplies all original λ/state comparisons and both fixed κ terms. -/
def primitiveOriginalRecordComparison
    {x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)} (f : x ⟶ y) :
    PrimitiveTotalCompletion.Comparison
      (primitiveOriginalRecordCompletion F ι fixed x) (primitiveOriginalRecordCompletion F ι fixed y) :=
  PrimitiveTotalCompletion.Comparison.ofSemantic (primitiveOriginalRecordHom F ι fixed f)

/-- The classified original theory component is precisely the original outer record comparison. -/
theorem primitiveOriginalRecordComparison_theory
    {x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)} (f : x ⟶ y) (i : J) :
    ((primitiveOriginalRecordComparison F ι fixed f).vertexIso i).theoryIso.hom =
      (f.fst.hom.iso.hom.app i).base := rfl

/-- The classified state component stays in the same original theory fiber. -/
theorem primitiveOriginalRecordComparison_state
    {x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)} (f : x ⟶ y) (i : J) :
    ((primitiveOriginalRecordComparison F ι fixed f).vertexIso i).stateIso.hom =
      (f.fst.hom.iso.hom.app i).fiber :=
  TotalEndpointIso.ofIso_stateIso_hom _

/-- The classifier recovers the whole original outer comparison in its semantic direction, including the fixed equation. -/
theorem primitiveOriginalRecordComparison_recovery
    {x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)} (f : x ⟶ y) :
    (primitiveOriginalRecordComparison F ι fixed f).toSemantic = primitiveOriginalRecordHom F ι fixed f :=
  PrimitiveTotalCompletion.Comparison.toSemantic_ofSemantic _


/-- Every actual comparison of the reconstructed D2 packets gives the complete original outer-fiber comparison. -/
def primitiveOriginalRecordHomInverse
    {x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)}
    (f : lawfulPrimitiveTotalCompletionEval F ι fixed (primitiveOriginalRecordCompletion F ι fixed x) ⟶
      lawfulPrimitiveTotalCompletionEval F ι fixed (primitiveOriginalRecordCompletion F ι fixed y)) : x ⟶ y :=
  endpointFiberHom (primitiveDiagramRecords F ⋙ diagramRestriction ι) (Core.mk fixed)
    (InducedCategory.homMk f.fst) (by
      apply Core.hom_ext
      apply NatTrans.ext
      funext q
      have h := congrArg (fun g => g.iso.hom.app q)
        (endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) f)
      change f.fst.iso.hom.app (ι.obj q) ≫ y.iso.hom.iso.hom.app q = x.iso.hom.iso.hom.app q
      change f.fst.iso.hom.app (ι.obj q) ≫
          (TotalEndpointIso.ofIso (y.iso.hom.iso.app q)).toHom =
        (TotalEndpointIso.ofIso (x.iso.hom.iso.app q)).toHom at h
      simpa only [totalEndpointIso_ofIso_toHom] using h)

/-- The actual D2 Hom and the whole original-record fiber Hom are recovered in both directions. -/
def primitiveOriginalRecordHomEquiv (x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)) :
    (x ⟶ y) ≃
      (lawfulPrimitiveTotalCompletionEval F ι fixed (primitiveOriginalRecordCompletion F ι fixed x) ⟶
        lawfulPrimitiveTotalCompletionEval F ι fixed (primitiveOriginalRecordCompletion F ι fixed y)) where
  toFun := primitiveOriginalRecordHom F ι fixed
  invFun := primitiveOriginalRecordHomInverse F ι fixed
  left_inv f := by
    apply CategoricalPullback.hom_ext
    · exact InducedCategory.hom_ext rfl
    · exact Subsingleton.elim _ _
  right_inv f := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- Independent original λ/state/edge/fixed κ packets classify every original outer-fiber comparison. -/
def primitiveOriginalRecordComparisonEquiv (x y : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F)) :
    (x ⟶ y) ≃ PrimitiveTotalCompletion.Comparison
      (primitiveOriginalRecordCompletion F ι fixed x) (primitiveOriginalRecordCompletion F ι fixed y) :=
  (primitiveOriginalRecordHomEquiv F ι fixed x y).trans
    { toFun := PrimitiveTotalCompletion.Comparison.ofSemantic
      invFun := PrimitiveTotalCompletion.Comparison.toSemantic
      left_inv := PrimitiveTotalCompletion.Comparison.toSemantic_ofSemantic
      right_inv := PrimitiveTotalCompletion.Comparison.ofSemantic_toSemantic }



/-- Every D2 packet comparison acts on the complete original α-free record and its one fixed-identification equation. -/
def primitiveCompletionOriginalRecords :
    PrimitiveTotalCompletion F ι fixed ⥤ OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F) where
  obj := primitiveCompletionOriginalRecord F ι fixed
  map f := ⟨InducedCategory.homMk f.hom.fst, f.hom.snd, f.hom.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The actual D1 replacement displays all D2 original records, retaining the full primitive comparison. -/
def primitiveCompletionStrictDisplays (hinj : Function.Injective ι.obj) :=
  primitiveCompletionOriginalRecords F ι fixed ⋙
    restoreOriginalDiagramRecords ι fixed (primitiveDiagramRecords F) ⋙
      strictifyExpandedDiagramRecords ι fixed (primitiveDiagramRecords F) hinj


variable (hinj : Function.Injective ι.obj) {E : Type evu}
  (evaluation : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F) ⥤ Discrete E) (V : Set E)

/-- D3 strictification now consumes the actual D2 primitive record constructor and the original H/V inputs of §8.3. -/
def primitiveEvaluatedDiagramStrictification :=
  originalEvaluatedDiagramStrictificationEquivalence ι fixed (primitiveDiagramRecords F) hinj evaluation V

end OriginalTotal


section NativeFixed
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {B : Type b} [Category.{hb} B] (F : TheorySemantics.{b,hb,w,hw} B) (T : B)
  (Raw : F.obj (.mk (op T)) → F.obj (.mk (op T)) → Type a)
  (hom : ∀ A B, Raw A B ≃ (A ⟶ B))
  (ι : K ⥤ J) (fixed : K ⥤ F.obj (.mk (op T)))

/-- D2's original native fixed models and raw primitive H enter the same total original-record fiber through the actual unit. -/
def nativePrimitiveDiagramOriginalRecord (D : NativePrimitiveFixedCompletion Raw hom ι fixed) :
    OriginalDiagramRecordFiber ι (fixed ⋙ Pseudofunctor.CoGrothendieck.ι F T) (primitiveDiagramRecords F) :=
  let X := (diagramCompletionPostcompose ι fixed (Pseudofunctor.CoGrothendieck.ι F T)).obj
    (nativePrimitiveFixedEval Raw hom ι fixed D)
  ⟨readPrimitiveDiagramRecord F X.fst, X.snd, X.iso⟩

/-- Removing the actual total unitor and applying D2's native all-Hom inverse restores every original raw H. -/
theorem nativePrimitiveDiagramOriginalRecord_edge
    (D : NativePrimitiveFixedCompletion Raw hom ι fixed) {i l : J} (f : i ⟶ l) :
    (hom _ _).symm
      (((nativePrimitiveDiagramOriginalRecord F T Raw hom ι fixed D).fst.val.state f) ≫
        (F.mapId (.mk (op T))).hom.toNatTrans.app (D.val.vertex l)) = D.val.edge f := by
  change (hom _ _).symm
    ((hom _ _ (D.val.edge f) ≫ (F.mapId (.mk (op T))).inv.toNatTrans.app (D.val.vertex l)) ≫
      (F.mapId (.mk (op T))).hom.toNatTrans.app (D.val.vertex l)) = D.val.edge f
  rw [Category.assoc]
  have cancel := (Cat.Hom.toNatIso (F.mapId (.mk (op T)))).inv_hom_id_app (D.val.vertex l)
  change (F.mapId (.mk (op T))).inv.toNatTrans.app (D.val.vertex l) ≫
    (F.mapId (.mk (op T))).hom.toNatTrans.app (D.val.vertex l) = 𝟙 _ at cancel
  rw [cancel]
  change (hom (D.val.vertex i) (D.val.vertex l)).symm
    (hom (D.val.vertex i) (D.val.vertex l) (D.val.edge f) ≫ (𝟙 (D.val.vertex l))) = D.val.edge f
  have collapse : hom (D.val.vertex i) (D.val.vertex l) (D.val.edge f) ≫ (𝟙 (D.val.vertex l)) =
      hom (D.val.vertex i) (D.val.vertex l) (D.val.edge f) := CategoryTheory.Category.comp_id _
  exact (congrArg (hom (D.val.vertex i) (D.val.vertex l)).symm collapse).trans
    ((hom _ _).symm_apply_apply _)

end NativeFixed

section OriginalFixed
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (T : Theory.{r}) (ι : K ⥤ J) (fixed : K ⥤ Model T)

/-- D2's primary fixed-theory primitive packet enters the same original-record fiber through the native total unit. -/
def primitiveFixedOriginalRecord (D : PrimitiveFixedCompletion T ι fixed) :
    OriginalDiagramRecordFiber ι (fixed ⋙ Pseudofunctor.CoGrothendieck.ι setTheorySemantics T)
      (primitiveDiagramRecords setTheorySemantics) :=
  let X := (diagramCompletionPostcompose ι fixed (Pseudofunctor.CoGrothendieck.ι setTheorySemantics T)).obj
    (lawfulPrimitiveFixedCompletionEval T ι fixed D)
  ⟨readPrimitiveDiagramRecord setTheorySemantics X.fst, X.snd, X.iso⟩

/-- The primary fixed-theory record recovers the full original primitive StructureMap at every edge and every sort. -/
theorem primitiveFixedOriginalRecord_edge (D : PrimitiveFixedCompletion T ι fixed)
    {i l : J} (f : i ⟶ l) :
    (((primitiveFixedOriginalRecord T ι fixed D).fst.val.state f) ≫
      (setTheorySemantics.mapId (.mk (op T))).hom.toNatTrans.app (D.val.diagram.vertex l)).hom =
      D.val.diagram.edge f := by
  let unit := Cat.Hom.toNatIso (setTheorySemantics.mapId (.mk (op T)))
  have equation :
      (((ObjectProperty.homMk (D.val.diagram.edge f) : D.val.diagram.vertex i ⟶ D.val.diagram.vertex l) ≫
        unit.inv.app (D.val.diagram.vertex l)) ≫ unit.hom.app (D.val.diagram.vertex l)) =
      ObjectProperty.homMk (D.val.diagram.edge f) := by
    rw [Category.assoc, unit.inv_hom_id_app]
    exact CategoryTheory.Category.comp_id _
  exact congrArg (fun H : D.val.diagram.vertex i ⟶ D.val.diagram.vertex l => H.hom) equation

end OriginalFixed

section NativeTransport
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {A : Type a} [Category.{ha} A] {B : Type b} [Category.{hb} B]
  (family : CoefficientTheoryFamily.{a,b,ha,hb,hw,w} A B)
  {R S : A} (f : R ⟶ S) (ι : K ⥤ J) (fixed : K ⥤ TotalCategory (family.obj (.mk R)))
  (hinj : Function.Injective ι.obj)

/-- Actual coefficient change and its native χ feed the same D2 record constructor and D3 strict display. -/
def primitiveCoefficientStrictDiagramTransport :=
  primitiveCoefficientDiagramTransport family f ι fixed ⋙
    primitiveCompletionStrictDisplays (family.obj (.mk S)) ι
      (fixed ⋙ Pseudofunctor.CoGrothendieck.map (family.map f.toLoc)) hinj

/-- The retained record edge after coefficient transport is the entire native image, including its original χ state component. -/
theorem primitiveCoefficientStrictDiagramTransport_edge
    (D : PrimitiveTotalCompletion (family.obj (.mk R)) ι fixed) {i l : J} (g : i ⟶ l) :
    ((primitiveCoefficientStrictDiagramTransport family f ι fixed hinj).obj D).obj.fst.val.edge g =
      (Pseudofunctor.CoGrothendieck.map (family.map f.toLoc)).map (D.val.diagram.edge g) := rfl

end NativeTransport

section NativeShapeCell
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  {B : Type b} [Category.{hb} B] {B' : Type b'} [Category.{hb'} B']
  (F : TheorySemantics.{b,hb,w,hw} B) (G : TheorySemantics.{b',hb',w',hw'} B')
  (ι : K ⥤ J) (fixed : K ⥤ TotalCategory F)
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L)
  (H : TotalCategory F ⥤ TotalCategory G) (hinj : Function.Injective ι'.obj)

/-- The whole D2 shape/meaning cell, including its fixed identification, acts on D3's same original primitive strict displays. -/
def primitiveStrictDiagramShapeMeaningCell :=
  Functor.isoWhiskerRight (primitiveTotalShapePostcomposeCell F G ι fixed ι' L l e H)
    (primitiveCompletionStrictDisplays G ι' (l ⋙ (fixed ⋙ H)) hinj)

end NativeShapeCell

section NativeContext
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {I : Type b} [Category.{hb} I] (C : SetTheory.ChosenInterpretations.{r} I)
  {U V : C.ClosedContextFamily} (inside : U ≤ V) (ι : K ⥤ J)
  (fixed : K ⥤ TotalCategory (C.models V).toPseudoFunctor')
  (hinj : Function.Injective ι.obj)

/-- Original supported contexts act on the actual D2 primitive records before D3's strict replacement. -/
def primitiveContextStrictDiagramTransport :=
  primitiveContextDiagramTransport C inside ι fixed ⋙
    primitiveCompletionStrictDisplays (C.models U).toPseudoFunctor' ι
      (fixed ⋙ C.contextModelRestriction inside) hinj

/-- Every transported original edge is the entire native context image, retaining its original theory/state interchange. -/
theorem primitiveContextStrictDiagramTransport_edge
    (D : PrimitiveTotalCompletion (C.models V).toPseudoFunctor' ι fixed) {i l : J} (f : i ⟶ l) :
    ((primitiveContextStrictDiagramTransport C inside ι fixed hinj).obj D).obj.fst.val.edge f =
      (C.contextModelRestriction inside).map (D.val.diagram.edge f) := rfl

end NativeContext

section OriginalPresentation
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {B : Type b} [Category.{hb} B] (F : TheorySemantics.{b,hb,w,hw} B)
  {A : Type a} [Category.{ha} A] (ι : K ⥤ J) (fixed : K ⥤ TotalCategory F)
  (meaning : TotalCategory F ≌ A) {fixed' : K ⥤ A} (δ : fixed ⋙ meaning.functor ≅ fixed')
  {E : Type evu} (evaluation : OriginalDiagramRecordFiber ι fixed (primitiveDiagramRecords F) ⥤ Discrete E)
  (V : Set E) (hinj : Function.Injective ι.obj)

/-- The semantic equivalence and specified δ of Theorem 8.12(6) act on the actual D2 original primitive records. -/
def primitiveStrictDiagramPresentation :=
  strictEvaluatedDiagramPresentationEquivalence ι fixed (primitiveDiagramRecords F) meaning δ evaluation V hinj

/-- The entire primitive theory/state record is kept by the actual presentation response, along with its original evaluation witness. -/
theorem primitiveStrictDiagramPresentation_record
    (x : EvaluatedFiber ((IsStrictExpandedDiagram ι fixed (primitiveDiagramRecords F)).ι ⋙
      expandedDiagramEvaluation ι fixed (primitiveDiagramRecords F) evaluation) V) :
    ((primitiveStrictDiagramPresentation F ι fixed meaning δ evaluation V hinj).functor.obj x).fst.obj.fst =
      x.fst.obj.fst := rfl

end OriginalPresentation

section OriginalQuotients
variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (fixed : K ⥤ TotalModel)

/-- The independent D2 quotient packet supplies the original diagram record and its one actual outer α. -/
def primitiveQuotientOriginalRecord (D : PrimitiveQuotientCompletion ι fixed) :=
  primitiveCompletionOriginalRecord setTheorySemantics ι fixed (PrimitiveQuotientCompletion.toTotal D)

/-- All original quotient classes, rather than only their representative values, survive the real record projection. -/
theorem primitiveQuotientOriginalRecord_class (D : PrimitiveQuotientCompletion ι fixed)
    {i l : J} (f : i ⟶ l) :
    PrimitiveChangeQuotient.ofTotalHom ((primitiveQuotientOriginalRecord ι fixed D).fst.val.edge f) =
      D.val.diagram.edge f := PrimitiveChangeQuotient.ofTotalHom_toTotalHom _

/-- The same original fixed theory γ and state identification enter the outer record fiber literally. -/
theorem primitiveQuotientOriginalRecord_alpha (D : PrimitiveQuotientCompletion ι fixed) (q : K) :
    ((primitiveQuotientOriginalRecord ι fixed D).iso.hom.iso.app q).hom = (D.val.fixedIso q).toHom := rfl

/-- Strictification of an actual D2 quotient packet retains each complete original quotient class in the record. -/
theorem primitiveQuotientStrictification_class (D : PrimitiveQuotientCompletion ι fixed)
    (hinj : Function.Injective ι.obj) {i l : J} (f : i ⟶ l) :
    let x := (restoreOriginalDiagramRecords ι fixed (primitiveDiagramRecords setTheorySemantics)).obj
      (primitiveQuotientOriginalRecord ι fixed D)
    PrimitiveChangeQuotient.ofTotalHom
      (((strictifyExpandedDiagramRecords ι fixed (primitiveDiagramRecords setTheorySemantics) hinj).obj x).obj.fst.val.edge f) =
      D.val.diagram.edge f := PrimitiveChangeQuotient.ofTotalHom_toTotalHom _

end OriginalQuotients

/-- Constant coefficient records map to ordinary diagrams by the original record functor.
Implementation notes: the coherence calculation stays in abstract categories to avoid unfolding the actual total-model category. -/
private def constantPrimitiveDiagramRecordComparison
    (Base : Type cb) [Category.{hcb} Base]
    {C : Type cc} [Category.{hcc} C] {A : Type cm} [Category.{hcm} A]
    {J : Type j} [Category.{hj} J] (records : C ⥤ Core (J ⥤ A)) :
    FamilyComparison ((Functor.const Base).obj (Cat.of C)).toPseudoFunctor'
      (diagramGroupoidFamily ((Functor.const Base).obj (Cat.of A)).toPseudoFunctor' J) where
  app _ := records
  naturality _ := Iso.refl _
  unit b x := by
    have sourceUnit :
        (Cat.Hom.toNatIso (((Functor.const Base).obj (Cat.of C)).toPseudoFunctor'.mapId (.mk b))).hom.app x = 𝟙 x := by
      simp only [Functor.toPseudoFunctor'_mapId, Cat.Hom.toNatIso, eqToIso.hom, eqToHom_refl]
      rfl
    rw [sourceUnit, records.map_id (show C from x)]
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (𝟙 _) ≫
      (((Cat.Hom.toNatIso
        ((diagramGroupoidFamily ((Functor.const Base).obj (Cat.of A)).toPseudoFunctor' J).mapId (.mk b))).hom.app
          (records.obj x)).iso.hom.app i) = 𝟙 _
    rw [Category.id_comp, diagramGroupoidFamily_unit_component]
    simp only [Functor.toPseudoFunctor'_mapId, eqToIso.hom, eqToHom_refl]
    rfl
  composition f g x := by
    have sourceComp :
        (Cat.Hom.toNatIso (((Functor.const Base).obj (Cat.of C)).toPseudoFunctor'.mapComp f.toLoc g.toLoc)).hom.app x =
          𝟙 x := by
      simp only [Functor.toPseudoFunctor'_mapComp, Cat.Hom.toNatIso, eqToIso.hom, eqToHom_refl]
      rfl
    rw [sourceComp, records.map_id (show C from x)]
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (𝟙 _) ≫
      (((Cat.Hom.toNatIso
        ((diagramGroupoidFamily ((Functor.const Base).obj (Cat.of A)).toPseudoFunctor' J).mapComp f.toLoc g.toLoc)).hom.app
          (records.obj x)).iso.hom.app i) = (𝟙 _) ≫ (𝟙 _) ≫ (𝟙 _)
    rw [Category.id_comp, diagramGroupoidFamily_comp_component]
    simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.hom, eqToHom_refl, Category.id_comp]
    rfl

section ActualSetCoefficient
variable (R : Type r) [CommRing R] {J : Type j} [Category.{hj} J]

/-- Original primitive set-theory diagrams form their actual constant coefficient family, as in Setting 7.1. -/
def primitiveSetDiagramRecordFamily :=
  ((Functor.const (CommAlgCat.{r} R)).obj (Cat.of (PrimitiveDiagramRecords (J := J) setTheorySemantics))).toPseudoFunctor'

/-- The actual constant original-record family uses precisely the existing induced groupoid on every coefficient fiber. -/
local instance primitiveSetDiagramRecordGroupoid :
    ∀ S : CommAlgCat.{r} R, IsGroupoid ((primitiveSetDiagramRecordFamily (J := J) R).obj (.mk S)) :=
  fun _ => inferInstanceAs (IsGroupoid (PrimitiveDiagramRecords (J := J) setTheorySemantics))

/-- The D2 original-data evaluation is a whole comparison to the actual native total-set diagram coefficient family. -/
def primitiveSetDiagramRecordEvaluation :
    FamilyComparison (primitiveSetDiagramRecordFamily (J := J) R)
      (diagramGroupoidFamily (PrimitiveOutputRules.setModelFamily (CommAlgCat.{r} R)) J) :=
  constantPrimitiveDiagramRecordComparison (CommAlgCat.{r} R) (primitiveDiagramRecords setTheorySemantics)

variable {K : Type k} [Category.{hk} K] (ι : K ⥤ J) (fixed : K ⥤ TotalModel)
  (E : CommAlgCat.{r} R ⥤ Type evu) (V : Subfunctor E)
  (ev : FamilyComparison
    (coefficientDiagramRecordEndpointFamily (PrimitiveOutputRules.setModelFamily (CommAlgCat.{r} R))
      (primitiveSetDiagramRecordFamily R) (primitiveSetDiagramRecordEvaluation R) ι fixed)
    (discreteValueFamily E))
  (hinj : Function.Injective ι.obj)

/-- The full D3 coefficient strictification consumes the actual original primitive set record family. -/
def primitiveSetStrictDiagramCoefficientFamily :=
  componentwiseStrictDiagramCoefficientFamily (PrimitiveOutputRules.setModelFamily (CommAlgCat.{r} R))
    (primitiveSetDiagramRecordFamily R) (primitiveSetDiagramRecordEvaluation R) ι fixed E V ev hinj

/-- D3's actual read comparison, with its generated equivalences, is instantiated on the same D2 original primitive records. -/
def primitiveSetStrictDiagramReadComparison :=
  componentwiseStrictDiagramReadComparison (PrimitiveOutputRules.setModelFamily (CommAlgCat.{r} R))
    (primitiveSetDiagramRecordFamily R) (primitiveSetDiagramRecordEvaluation R) ι fixed E V ev hinj

/-- Actual coefficient transport retains every original whole primitive H in its original record. -/
theorem primitiveSetStrictDiagramCoefficient_edge {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : StrictCoefficientDiagramRecordFiber (PrimitiveOutputRules.setModelFamily (CommAlgCat.{r} R))
      (primitiveSetDiagramRecordFamily R) (primitiveSetDiagramRecordEvaluation R) ι fixed E V ev S)
    {i l : J} (g : i ⟶ l) :
    ((((primitiveSetStrictDiagramCoefficientFamily R ι fixed E V ev hinj).map f.toLoc).toFunctor.obj x).fst.obj.fst.val.edge g) =
      x.fst.obj.fst.val.edge g := rfl

end ActualSetCoefficient


namespace PrimitiveDiagramRecordGate
open PrimitiveDiagramDataExamples SetTotalIsoExamples TotalComparisonSquareBasicExamples

/-- The fixed target is generated from D2's original Boolean raw state and its original η/κ Laws. -/
def fixed : WalkingParallelPair ⥤ TotalModel :=
  (parallelData changeTrue).toFunctor (parallel_base_laws _) (parallel_state_laws _)

/-- The nonstrict input keeps the original noninvertible H and nonidentity theory/state α of D2's fixture. -/
def packet : PrimitiveTotalCompletion setTheorySemantics (𝟭 WalkingParallelPair) fixed :=
  ⟨⟨parallelData changeFalse, fun i => TotalEndpointIso.ofIso (parallelOriginalComparison.app i)⟩,
    ⟨parallel_base_laws _, parallel_state_laws _, by
      intro q s f
      apply (TotalComparisonData.square_iff _ _ _).2
      simpa only [totalEndpointIso_ofIso_toHom] using (parallelOriginalComparison.hom.naturality f).symm⟩⟩

/-- The minimal original record is built from the independent D2 packet; no completed diagram or equivalence is an input. -/
def original := primitiveCompletionOriginalRecord setTheorySemantics (𝟭 WalkingParallelPair) fixed packet

/-- The actual D3 hatted display restores the same original raw packet and the same nonidentity fixed α. -/
def display := (restoreOriginalDiagramRecords (𝟭 WalkingParallelPair) fixed
  (primitiveDiagramRecords setTheorySemantics)).obj original

/-- Strictification retains the original raw noninvertible edge, rather than normalizing the record into its strict image. -/
theorem strict_record_edge :
    ((strictifyExpandedDiagramRecords (𝟭 WalkingParallelPair) fixed (primitiveDiagramRecords setTheorySemantics)
      Function.injective_id).obj display).obj.fst.val.state WalkingParallelPairHom.left = changeFalse.fiber := rfl

/-- The D2 original nonidentity theory component of α survives in the one outer fixed identification. -/
theorem original_alpha_theory (i : WalkingParallelPair) :
    (original.iso.hom.iso.hom.app i).base = theorySwap.hom := rfl

/-- The same original wrong state is rejected on the raw record entering the strict hatted display. -/
theorem wrong_state_rejected :
    ¬ (TotalComparisonData.mk comparisons.source comparisons.source).Square
      (display.fst.val.edge WalkingParallelPairHom.left) (display.fst.val.edge WalkingParallelPairHom.left) :=
  parallel_wrong_state

/-- The new raw record property rejects D2's independently supplied bad original state even with all base equations valid. -/
theorem wrong_record_laws : ¬ PrimitiveDiagramRecordLaws setTheorySemantics wrongTotalState := by
  intro law
  exact wrongTotalState_not_laws law.state

/-- The actual native tensor fixture uses the same α-free original-record constructor and its internally proved native classifier. -/
def tensorOriginal :=
  nativePrimitiveDiagramOriginalRecord
    (tensorDiagramSemantics ℚ PrimitiveTensorDiagramExamples.scalars) TensorTheory.PredicateExamples.theory
    _ (tensorFixedNativeHomEquiv ℚ PrimitiveTensorDiagramExamples.scalars TensorTheory.PredicateExamples.theory)
    _ _ NativeFixedTensorExamples.packet

/-- The original noninvertible linear H is read back whole after entering the actual tensor total row and removing its actual unit. -/
theorem tensorOriginal_edge :
    (tensorFixedNativeHomEquiv ℚ PrimitiveTensorDiagramExamples.scalars TensorTheory.PredicateExamples.theory _ _).symm
      (tensorOriginal.fst.val.state WalkingParallelPairHom.left ≫
        ((tensorDiagramSemantics ℚ PrimitiveTensorDiagramExamples.scalars).mapId
          (.mk (op TensorTheory.PredicateExamples.theory))).hom.toNatTrans.app
            (NativeFixedTensorExamples.packet.val.vertex WalkingParallelPair.one)) =
      NativeFixedTensorExamples.packet.val.edge WalkingParallelPairHom.left :=
  nativePrimitiveDiagramOriginalRecord_edge
    (tensorDiagramSemantics ℚ PrimitiveTensorDiagramExamples.scalars) TensorTheory.PredicateExamples.theory
    _ (tensorFixedNativeHomEquiv ℚ PrimitiveTensorDiagramExamples.scalars TensorTheory.PredicateExamples.theory)
    _ _ NativeFixedTensorExamples.packet WalkingParallelPairHom.left

end PrimitiveDiagramRecordGate
end SHIGURE.ConstrainedChanges
