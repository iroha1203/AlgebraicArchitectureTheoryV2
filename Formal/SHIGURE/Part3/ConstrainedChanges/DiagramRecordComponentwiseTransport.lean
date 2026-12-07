import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramShapeCoefficientComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.EvaluatedDiagramCoefficientStrictification

/-! # Componentwise transport of original hatted diagram records

Original record, actual completion and whole θ are transported before strict
replacement. Collapse reads the same original record with restricted θ followed
by displayed α. All comparisons are generated from the original record data.

Implementation notes: a private categorical-pullback calculation keeps the
categories and functors abstract. The family comparison is proved once for
original family variables; the actual coefficient families are substituted only
at the public boundary. No completed strict equivalence or χ is an input.
-/

universe b hb r j hj k hk u v c hc m hm ca hca aa haa ma hma da hda evu
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Compose the retained two gluing isomorphisms in abstract categories, preserving both original comparison coordinates. -/
private def recordPullbackCollapse {C : Type ca} [CategoryTheory.Category.{hca} C]
    {A : Type aa} [CategoryTheory.Category.{haa} A] {M : Type ma} [CategoryTheory.Category.{hma} M]
    {D : Type da} [CategoryTheory.Category.{hda} D]
    (Φ : C ⥤ A) (P : A ⥤ M) (Q : D ⥤ M) :
    CategoricalPullback Φ (CategoricalPullback.π₁ P Q) ⥤ CategoricalPullback (Φ ⋙ P) Q where
  obj x := ⟨x.fst, x.snd.snd, P.mapIso x.iso ≪≫ x.snd.iso⟩
  map {X Y} f := ⟨f.fst, f.snd.snd, by
    change P.map (Φ.map f.fst) ≫ (P.map _ ≫ _) = (P.map _ ≫ _) ≫ _
    rw [← CategoryTheory.Category.assoc, ← P.map_comp, f.w, P.map_comp, CategoryTheory.Category.assoc]
    change P.map X.iso.hom ≫ (P.map f.snd.fst ≫ Y.snd.iso.hom) =
      (P.map X.iso.hom ≫ X.snd.iso.hom) ≫ Q.map f.snd.snd
    rw [f.snd.w, ← CategoryTheory.Category.assoc]⟩
  map_id _ := CategoricalPullback.hom_ext rfl rfl
  map_comp _ _ := CategoricalPullback.hom_ext rfl rfl

section AbstractFamilies
variable {B : Type b} [CategoryTheory.Category.{hb} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  (H : Pseudofunctor (LocallyDiscrete B) Cat.{hm,m})
  (Φ : FamilyComparison F G) (P : FamilyComparison G H)
  (q : FamilyComparison (terminalGroupoidFamily (B := B)) H)

/-- The existing two-pullback construction displays original records over actual fixed completions. -/
private def expandedRecordPullbackFamily :=
  twoPullbackFamily F (twoPullbackFamily G (terminalGroupoidFamily (B := B)) H P q) G Φ
    (twoPullbackFirstProjection G (terminalGroupoidFamily (B := B)) H P q)

/-- The original restriction comparison moves transported θ across the restriction map before attaching α. -/
private theorem recordPullbackCollapse_gluing {S T : B} (f : S ⟶ T)
    (x : (expandedRecordPullbackFamily F G H Φ P q).obj (.mk S)) :
    let y := ((expandedRecordPullbackFamily F G H Φ P q).map f.toLoc).toFunctor.obj x
    ((P.app T).mapIso y.iso ≪≫ y.snd.iso).hom =
      (((endpointChangeFamily F H (Φ.comp P) q).map f.toLoc).toFunctor.obj
        ((recordPullbackCollapse (Φ.app S) (P.app S) (q.app S)).obj x)).iso.hom := by
  have n := (P.naturality f).hom.naturality x.iso.hom
  dsimp only [CategoryTheory.Functor.comp_map] at n
  change (P.app T).map
      (((Φ.naturality f).hom.app x.fst) ≫ ((G.map f.toLoc).toFunctor.map x.iso.hom ≫ (𝟙 _))) ≫
      ((P.naturality f).hom.app x.snd.fst ≫ (H.map f.toLoc).toFunctor.map x.snd.iso.hom ≫
        (q.naturality f).inv.app x.snd.snd) =
    ((P.app T).map ((Φ.naturality f).hom.app x.fst) ≫
      (P.naturality f).hom.app ((Φ.app S).obj x.fst)) ≫
      ((H.map f.toLoc).toFunctor.map ((P.app S).map x.iso.hom ≫ x.snd.iso.hom) ≫
        (q.naturality f).inv.app x.snd.snd)
  simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, CategoryTheory.Category.assoc, CategoryTheory.Category.comp_id] using
    congrArg (fun a => (P.app T).map ((Φ.naturality f).hom.app x.fst) ≫ a ≫
      (H.map f.toLoc).toFunctor.map x.snd.iso.hom ≫ (q.naturality f).inv.app x.snd.snd) n

/-- Collapse is pseudonatural in all original family maps; no coefficient-specific pseudofunctor is expanded in its coherence proof. -/
private def recordPullbackCollapseComparison :
    FamilyComparison (expandedRecordPullbackFamily F G H Φ P q)
      (endpointChangeFamily F H (Φ.comp P) q) where
  app S := recordPullbackCollapse (Φ.app S) (P.app S) (q.app S)
  naturality {S T} f := NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      simp only [CategoryTheory.Functor.map_id, Iso.refl_hom, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
      exact (recordPullbackCollapse_gluing F G H Φ P q f x).symm)) (by
        intro x y β
        apply CategoricalPullback.hom_ext
        · change (F.map f.toLoc).toFunctor.map β.fst ≫ (𝟙 _) =
            (𝟙 _) ≫ (F.map f.toLoc).toFunctor.map β.fst
          rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
        · change (_ : (x.snd.snd : Discrete PUnit.{1}) ⟶ (y.snd.snd : Discrete PUnit.{1})) = _
          exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd.snd y.snd.snd) _ _)
  unit S x := by
    apply CategoricalPullback.hom_ext
    · change (𝟙 _) ≫ (F.mapId (.mk S)).hom.toNatTrans.app x.fst =
        (F.mapId (.mk S)).hom.toNatTrans.app x.fst
      exact CategoryTheory.Category.id_comp _
    · change (_ : (x.snd.snd : Discrete PUnit.{1}) ⟶ (x.snd.snd : Discrete PUnit.{1})) = _
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd.snd x.snd.snd) _ _
  composition {S T U} f g x := by
    apply CategoricalPullback.hom_ext
    · change (𝟙 _) ≫ (F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.fst =
        (F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.fst ≫ (𝟙 _) ≫
          (F.map g.toLoc).toFunctor.map (𝟙 _)
      rw [CategoryTheory.Functor.map_id]
      simp only [CategoryTheory.Category.id_comp]
      exact (CategoryTheory.Category.comp_id _).symm
    · change (_ : (x.snd.snd : Discrete PUnit.{1}) ⟶ (x.snd.snd : Discrete PUnit.{1})) = _
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd.snd x.snd.snd) _ _

end AbstractFamilies

/-- Discrete evaluation comparisons have unique morphisms in the native discrete category. -/
private theorem discreteEvaluationComparison {E : Type*} {x y : Discrete E} (f g : x ⟶ y) : f = g :=
  Subsingleton.elim f g

section AbstractEvaluation
variable {B : Type b} [Category.{hb} B]
  (F : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  (G : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  (collapse : FamilyComparison F G) (E : B ⥤ Type evu) (V : Subfunctor E)
  (ev : FamilyComparison G (discreteValueFamily E))

/-- Impose the same original evaluation subfunctor after an already constructed record comparison. -/
private def evaluatedRecordComparison :
    FamilyComparison
      (twoPullbackFamily F (discreteValueFamily V.toFunctor) (discreteValueFamily E)
        (collapse.comp ev) (FamilyComparison.ofStrong (discreteValueTransformation V.ι)))
      (twoPullbackFamily G (discreteValueFamily V.toFunctor) (discreteValueFamily E)
        ev (FamilyComparison.ofStrong (discreteValueTransformation V.ι))) where
  app S := pullbackMap (collapse.app S) (𝟭 (Discrete (E.obj S))) (𝟭 (Discrete (V.obj S)))
    (Iso.refl _) (Iso.refl _)
  naturality {S T} f := NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    ((collapse.naturality f).app x.fst) (Iso.refl _) (discreteEvaluationComparison _ _)) (by
      intro x y β
      apply CategoricalPullback.hom_ext
      · exact (collapse.naturality f).hom.naturality β.fst
      · exact discreteEvaluationComparison _ _)
  unit S x := by
    apply CategoricalPullback.hom_ext
    · exact collapse.unit S x.fst
    · exact discreteEvaluationComparison _ _
  composition f g x := by
    apply CategoricalPullback.hom_ext
    · exact collapse.composition f g x.fst
    · exact discreteEvaluationComparison _ _

end AbstractEvaluation

attribute [local instance] originalCoefficientRecordGroupoid
variable {R : Type r} [CommRing R]
  (M : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u})
  {J : Type j} [CategoryTheory.Category.{hj} J] {K : Type k} [CategoryTheory.Category.{hk} K]
  (Records : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{hc,c})
  [∀ S : CommAlgCat.{r} R, IsGroupoid (Records.obj (.mk S))]
  (Φ : FamilyComparison Records (diagramGroupoidFamily M J))
  (ι : K ⥤ J) (fixed : K ⥤ M.obj (.mk (CommAlgCat.of R R)))

/-- Actual hatted coefficient transport displays the same independent record, actual completion and whole θ. -/
abbrev componentwiseExpandedDiagramFamily :=
  expandedRecordPullbackFamily Records (diagramGroupoidFamily M J) (diagramGroupoidFamily M K)
    Φ (diagramRestrictionFamilyComparison M J ι)
    (coefficientRealizationPoint (diagramGroupoidFamily M K) (Core.mk fixed))

/-- Substitute the actual semantic, original record and fixed-point data into the generated whole family comparison. -/
abbrev componentwiseDiagramCollapseComparison :=
  recordPullbackCollapseComparison Records (diagramGroupoidFamily M J) (diagramGroupoidFamily M K)
    Φ (diagramRestrictionFamilyComparison M J ι)
    (coefficientRealizationPoint (diagramGroupoidFamily M K) (Core.mk fixed))

omit [∀ S : CommAlgCat.{r} R, IsGroupoid (Records.obj (.mk S))] in
/-- The complete original record and all its admissibility witnesses survive the actual componentwise collapse literally. -/
theorem componentwiseDiagramCollapseComparison_record (S : CommAlgCat.{r} R)
    (x : (componentwiseExpandedDiagramFamily M Records Φ ι fixed).obj (.mk S)) :
    (((componentwiseDiagramCollapseComparison M Records Φ ι fixed).app S).obj x).fst = x.fst := rfl

omit [∀ S : CommAlgCat.{r} R, IsGroupoid (Records.obj (.mk S))] in
/-- Every original comparison γ is retained, so original witness loops are not discarded. -/
theorem componentwiseDiagramCollapseComparison_map_record (S : CommAlgCat.{r} R)
    {x y : (componentwiseExpandedDiagramFamily M Records Φ ι fixed).obj (.mk S)} (β : x ⟶ y) :
    (((componentwiseDiagramCollapseComparison M Records Φ ι fixed).app S).map β).fst = β.fst := rfl

attribute [local instance] strictExpandedDiagramRecordsGroupoid
variable (E : CommAlgCat.{r} R ⥤ Type evu) (V : Subfunctor E)
  (ev : FamilyComparison (coefficientDiagramRecordEndpointFamily M Records Φ ι fixed) (discreteValueFamily E))
  (hinj : Function.Injective ι.obj)

/-- The original evaluation is read through the constructed collapse, so it retains dependence on the full fixed identification. -/
abbrev componentwiseEvaluatedDiagramFamily :=
  twoPullbackFamily (componentwiseExpandedDiagramFamily M Records Φ ι fixed)
    (discreteValueFamily V.toFunctor) (discreteValueFamily E)
    ((componentwiseDiagramCollapseComparison M Records Φ ι fixed).comp ev)
    (FamilyComparison.ofStrong (discreteValueTransformation V.ι))

/-- The actual evaluation comparison retains the original subfunctor witness on every record and comparison. -/
abbrev componentwiseEvaluatedDiagramCollapseComparison :=
  evaluatedRecordComparison (componentwiseExpandedDiagramFamily M Records Φ ι fixed)
    (coefficientDiagramRecordEndpointFamily M Records Φ ι fixed)
    (componentwiseDiagramCollapseComparison M Records Φ ι fixed) E V ev

/-- D1 strict replacement is performed on the independently transported actual completion, without replacing its original record. -/
def componentwiseStrictDiagramEquivalence (S : CommAlgCat.{r} R) :
    StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S ≌
      (componentwiseEvaluatedDiagramFamily M Records Φ ι fixed E V ev).obj (.mk S) :=
  evaluatedExpandedDiagramStrictificationEquivalence ι
    (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S) hinj (ev.app S) (V.obj S)

/-- Componentwise actual transport followed by D1 strictification inherits its entire coherence from the constructed fiber equivalences. -/
def componentwiseStrictDiagramCoefficientFamily :=
  equivalentFiberFamily (componentwiseEvaluatedDiagramFamily M Records Φ ι fixed E V ev)
    (fun S => Cat.of (StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S))
    (componentwiseStrictDiagramEquivalence M Records Φ ι fixed E V ev hinj)

/-- The two actual strict transports compare by reading the same original H/V record and restoring its strict display. -/
def componentwiseStrictDiagramReadComparison :=
  ((equivalentFiberEvaluation (componentwiseEvaluatedDiagramFamily M Records Φ ι fixed E V ev)
    (fun S => Cat.of (StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S))
    (componentwiseStrictDiagramEquivalence M Records Φ ι fixed E V ev hinj)).comp
      (componentwiseEvaluatedDiagramCollapseComparison M Records Φ ι fixed E V ev)).comp
        (strictEvaluatedDiagramCoefficientRestoration M Records Φ ι fixed E V ev hinj)

/-- Both strict transports recover every hatted object and comparison through the original record, with no added equivalence premise. -/
def componentwiseStrictDiagramRecoveryEquivalence (S : CommAlgCat.{r} R) :
    StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S ≌
      StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S :=
  (componentwiseStrictDiagramEquivalence M Records Φ ι fixed E V ev hinj S).trans
    ((evaluatedPresentation (expandedDiagramRecordEquivalence ι
      (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (Φ.app S))
      (ev.app S) (V.obj S)).trans
        (strictCoefficientDiagramRecordEquivalence M Records Φ ι fixed E V ev hinj S).symm)

/-- The family comparison and the constructed whole fiber equivalence act by the same complete functor. -/
theorem componentwiseStrictDiagramReadComparison_functor (S : CommAlgCat.{r} R) :
    (componentwiseStrictDiagramReadComparison M Records Φ ι fixed E V ev hinj).app S =
      (componentwiseStrictDiagramRecoveryEquivalence M Records Φ ι fixed E V ev hinj S).functor := rfl

/-- The componentwise strict transport keeps exactly the original transported record and all its admissibility witnesses. -/
theorem componentwiseStrictDiagramCoefficient_record {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    ((((componentwiseStrictDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj).map f.toLoc).toFunctor.obj x).fst.obj.fst) =
      (Records.map f.toLoc).toFunctor.obj x.fst.obj.fst := rfl

/-- The original V value follows its given functor; the transported membership witness remains in the same Subfunctor. -/
theorem componentwiseStrictDiagramCoefficient_value {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    ((((componentwiseStrictDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj).map f.toLoc).toFunctor.obj x).snd.as.val) =
      E.map f x.snd.as.val := rfl

/-- The displayed actual D is precisely D1 replacement of the actual transported completion, not a newly chosen record diagram. -/
theorem componentwiseStrictDiagramCoefficient_actual {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    let y := ((componentwiseExpandedDiagramFamily M Records Φ ι fixed).map f.toLoc).toFunctor.obj x.fst.obj
    (((componentwiseStrictDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj).map f.toLoc).toFunctor.obj x).fst.obj.snd =
      (diagramStrictification ι (fixed ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor) hinj y.snd).obj := rfl

/-- Strict transport postcomposes the original transported θ with the actual whole D→Dˢ comparison. -/
theorem componentwiseStrictDiagramCoefficient_theta {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    let y := ((componentwiseExpandedDiagramFamily M Records Φ ι fixed).map f.toLoc).toFunctor.obj x.fst.obj
    (((componentwiseStrictDiagramCoefficientFamily M Records Φ ι fixed E V ev hinj).map f.toLoc).toFunctor.obj x).fst.obj.iso =
      y.iso ≪≫ (diagramCompletionUnderlying ι
        (fixed ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor)).mapIso
          (diagramStrictificationIso ι (fixed ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor) hinj y.snd) := rfl

/-- Comparing the two strict transports preserves the same original record including its witness data. -/
theorem componentwiseStrictDiagramReadComparison_record (S : CommAlgCat.{r} R)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    (((componentwiseStrictDiagramReadComparison M Records Φ ι fixed E V ev hinj).app S).obj x).fst.obj.fst =
      x.fst.obj.fst := rfl

/-- Comparing the two strict transports keeps the full subset value and its membership witness literally. -/
theorem componentwiseStrictDiagramReadComparison_witness (S : CommAlgCat.{r} R)
    (x : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    (((componentwiseStrictDiagramReadComparison M Records Φ ι fixed E V ev hinj).app S).obj x).snd = x.snd := rfl

/-- The original comparison γ is unchanged even when the actual strict displays differ. -/
theorem componentwiseStrictDiagramReadComparison_map_record (S : CommAlgCat.{r} R)
    {x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S} (β : x ⟶ y) :
    (((componentwiseStrictDiagramReadComparison M Records Φ ι fixed E V ev hinj).app S).map β).fst.hom.fst =
      β.fst.hom.fst := by
  change (𝟙 _) ≫ β.fst.hom.fst ≫ (𝟙 _) = β.fst.hom.fst
  rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]

/-- All comparisons of the two strict displays are classified by the constructed whole equivalence. -/
def componentwiseStrictDiagramHomEquiv (S : CommAlgCat.{r} R)
    (x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S) :
    (x ⟶ y) ≃
      ((componentwiseStrictDiagramRecoveryEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj x ⟶
        (componentwiseStrictDiagramRecoveryEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj y) :=
  (componentwiseStrictDiagramRecoveryEquivalence M Records Φ ι fixed E V ev hinj S).fullyFaithfulFunctor.homEquiv

/-- Every complete source comparison, including its original witness loop, is recovered by reading then restoring. -/
theorem componentwiseStrictDiagramHomEquiv_left_inverse (S : CommAlgCat.{r} R)
    {x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S} (β : x ⟶ y) :
    (componentwiseStrictDiagramHomEquiv M Records Φ ι fixed E V ev hinj S x y).symm
      (componentwiseStrictDiagramHomEquiv M Records Φ ι fixed E V ev hinj S x y β) = β :=
  (componentwiseStrictDiagramHomEquiv M Records Φ ι fixed E V ev hinj S x y).symm_apply_apply β

/-- Every complete target comparison is recovered in the opposite whole-Hom inverse direction. -/
theorem componentwiseStrictDiagramHomEquiv_right_inverse (S : CommAlgCat.{r} R)
    {x y : StrictCoefficientDiagramRecordFiber M Records Φ ι fixed E V ev S}
    (β : (componentwiseStrictDiagramRecoveryEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj x ⟶
      (componentwiseStrictDiagramRecoveryEquivalence M Records Φ ι fixed E V ev hinj S).functor.obj y) :
    componentwiseStrictDiagramHomEquiv M Records Φ ι fixed E V ev hinj S x y
      ((componentwiseStrictDiagramHomEquiv M Records Φ ι fixed E V ev hinj S x y).symm β) = β :=
  (componentwiseStrictDiagramHomEquiv M Records Φ ι fixed E V ev hinj S x y).apply_symm_apply β

end SHIGURE.ConstrainedChanges
