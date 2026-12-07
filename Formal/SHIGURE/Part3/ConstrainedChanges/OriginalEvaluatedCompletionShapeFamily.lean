import Formal.SHIGURE.Part3.ConstrainedChanges.BasedDiagramCompletionPoint
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramShapeCoefficientComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalCompletionRecordSelector

/-! # Whole completion shape restriction over an arbitrary coefficient anchor -/

section

universe b hb j hj k hk j' hj' k' hk' u v a ha
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type b} [Category.{hb} B] (anchor : CompletionCoefficientAnchor B)
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (fixed : K ⥤ M.obj (.mk anchor.base))

/-- Generate the actual completion family from one original coefficient-R fixed diagram, with no supplied fixed-family certificate. -/
def basedBareDiagramCompletionFamily :=
  twoPullbackFamily (diagramGroupoidFamily M J) (terminalGroupoidFamily (B := B))
    (diagramGroupoidFamily M K) (diagramRestrictionFamilyComparison M J ι)
    (basedCompletionRealizationPoint anchor (diagramGroupoidFamily M K) (Core.mk fixed))

/-- Every coefficient fiber is the actual D1 completion groupoid of the original fixed diagram extended along its structure map. -/
theorem basedBareDiagramCompletionFamily_obj (S : B) :
    (basedBareDiagramCompletionFamily anchor M ι fixed).obj (.mk S) =
      Cat.of (DiagramCompletion ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor)) := rfl

/-- Coefficient transport keeps the whole actual diagram, including every noninvertible ordinary edge. -/
theorem basedBareDiagramCompletionFamily_diagram {S T : B} (f : S ⟶ T)
    (x : DiagramCompletion ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor)) :
    (((basedBareDiagramCompletionFamily anchor M ι fixed).map f.toLoc).toFunctor.obj x).fst.of =
      x.fst.of ⋙ (M.map f.toLoc).toFunctor := rfl

/-- All actual comparison components follow the original coefficient functor at each vertex. -/
theorem basedBareDiagramCompletionFamily_comparison {S T : B} (f : S ⟶ T)
    {x y : DiagramCompletion ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor)} (β : x ⟶ y) :
    ((((basedBareDiagramCompletionFamily anchor M ι fixed).map f.toLoc).toFunctor.map β).fst.iso) =
      CategoryTheory.Functor.isoWhiskerRight β.fst.iso (M.map f.toLoc).toFunctor := rfl

/-- The original fixed α is mapped by the actual coefficient functor, then composed with the inverse original coefficient comparison. -/
theorem basedBareDiagramCompletionFamily_identification {S T : B} (f : S ⟶ T)
    (x : DiagramCompletion ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor)) (i : K) :
    (fixedIdentification ι (fixed ⋙ (M.map (anchor.arrow T).toLoc).toFunctor)
      (((basedBareDiagramCompletionFamily anchor M ι fixed).map f.toLoc).toFunctor.obj x)).hom.app i =
      (M.map f.toLoc).toFunctor.map
          ((fixedIdentification ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor) x).hom.app i) ≫
        (basedCompletionRealizationComparison anchor (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso.hom.app i := by
  change (𝟙 _) ≫ ((M.map f.toLoc).toFunctor.map
    ((fixedIdentification ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor) x).hom.app i) ≫
      (basedCompletionRealizationComparison anchor (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso.hom.app i) = _
  rw [Category.id_comp]


/-- Evaluate a flexible original compositor on one original diagram vertex, using the accepted opaque compositor readout. -/
private theorem diagramFlexibleComposition_component {S T U : B}
    (f : S ⟶ T) (g : T ⟶ U) (fg : S ⟶ U) (h : f ≫ g = fg)
    (D : Core (K ⥤ M.obj (.mk S))) (i : K) :
    (((Cat.Hom.toNatIso ((diagramGroupoidFamily M K).mapComp' f.toLoc g.toLoc fg.toLoc
      (congrArg (fun q : S ⟶ U => q.toLoc) h))).hom.app D).iso.hom.app i) =
      (M.mapComp' f.toLoc g.toLoc fg.toLoc
        (congrArg (fun q : S ⟶ U => q.toLoc) h)).hom.toNatTrans.app (D.of.obj i) := by
  cases h
  simpa only [Quiver.Hom.comp_toLoc, Pseudofunctor.mapComp'_eq_mapComp] using
    diagramGroupoidFamily_comp_component M K f g D i

/-- The generated coefficient point comparison on a diagram is the original semantic point comparison at each vertex. -/
private theorem basedDiagramPoint_component {S T : B} (f : S ⟶ T) (i : K) :
    ((basedCompletionRealizationComparison anchor (diagramGroupoidFamily M K) (Core.mk fixed) f).hom.iso.app i) =
      basedCompletionRealizationComparison anchor M (fixed.obj i) f := by
  apply Iso.ext
  exact diagramFlexibleComposition_component M
    (anchor.arrow S) f (anchor.arrow T) (anchor.triangle f) (Core.mk fixed) i

/-- Core inclusion reads the inverse of an arbitrary Core isomorphism without assuming its stored inverse is definitional. -/
private theorem coreIsomorphism_inverse {C : Type a} [Category.{ha} C]
    {X Y : Core C} (q : X ≅ Y) : q.inv.iso.hom = q.hom.iso.inv := by
  have h : (Core.inclusion C).mapIso q = q.hom.iso := by
    apply Iso.ext
    rfl
  exact congrArg Iso.inv h

/-- Inverse fixed-point comparisons likewise retain the original inverse semantic comparison. -/
private theorem basedDiagramPoint_inverse_component {S T : B}
    (f : S ⟶ T) (i : K) :
    (basedCompletionRealizationComparison anchor (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso.hom.app i =
      (basedCompletionRealizationComparison anchor M (fixed.obj i) f).inv := by
  rw [coreIsomorphism_inverse]
  change ((basedCompletionRealizationComparison anchor (diagramGroupoidFamily M K) (Core.mk fixed) f).hom.iso.app i).inv = _
  exact congrArg Iso.inv (basedDiagramPoint_component anchor M fixed f i)

/-- Read one coefficient-transformed edge as a native morphism, avoiding dependent rewriting of the whole functor. -/
private theorem basedDiagramCompletion_edge {S T : B} (f : S ⟶ T)
    (x : DiagramCompletion ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor))
    {i n : J} (a : i ⟶ n) :
    (((basedBareDiagramCompletionFamily anchor M ι fixed).map f.toLoc).toFunctor.obj x).fst.of.map a =
      (M.map f.toLoc).toFunctor.map (x.fst.of.map a) := rfl

variable {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L)

/-- Actual fixed-shape-square restriction in every coefficient fiber; D1 supplies all diagram and fixed-identification data. -/
def basedDiagramShapeRestriction (S : B) :
    (basedBareDiagramCompletionFamily anchor M ι fixed).obj (.mk S) ⥤
      (basedBareDiagramCompletionFamily anchor M ι' (l ⋙ fixed)).obj (.mk S) :=
  diagramCompletionShapeRestriction ι ι' L l e
    (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor)

/-- The entire ordinary diagram restricts along L, retaining all noninvertible edges. -/
theorem basedDiagramShapeRestriction_diagram (S : B)
    (x : (basedBareDiagramCompletionFamily anchor M ι fixed).obj (.mk S)) :
    ((basedDiagramShapeRestriction anchor M ι fixed ι' L l e S).obj x).fst.of = L ⋙ x.fst.of := rfl

/-- Every original comparison is restricted as a whole natural isomorphism. -/
theorem basedDiagramShapeRestriction_comparison (S : B)
    {x y : (basedBareDiagramCompletionFamily anchor M ι fixed).obj (.mk S)} (β : x ⟶ y) :
    ((basedDiagramShapeRestriction anchor M ι fixed ι' L l e S).map β).fst.iso =
      Functor.isoWhiskerLeft L β.fst.iso := rfl

/-- The shape square transports the original fixed α by the original inverse shape component. -/
theorem basedDiagramShapeRestriction_identification (S : B)
    (x : (basedBareDiagramCompletionFamily anchor M ι fixed).obj (.mk S)) (i : K') :
    (fixedIdentification ι' ((l ⋙ fixed) ⋙ (M.map (anchor.arrow S).toLoc).toFunctor)
      ((basedDiagramShapeRestriction anchor M ι fixed ι' L l e S).obj x)).hom.app i =
      x.fst.of.map (e.inv.app i) ≫
        (fixedIdentification ι (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor) x).hom.app (l.obj i) :=
  diagramCompletionShapeRestriction_fixed ι ι' L l e _ x i

/-- The actual coefficient/shape comparison retains all diagram and fixed-identification components; its χ is generated from M. -/
def basedDiagramShapeNaturality {S T : B} (f : S ⟶ T) :
    ((basedBareDiagramCompletionFamily anchor M ι fixed).map f.toLoc).toFunctor ⋙
        basedDiagramShapeRestriction anchor M ι fixed ι' L l e T ≅
      basedDiagramShapeRestriction anchor M ι fixed ι' L l e S ⋙
        ((basedBareDiagramCompletionFamily anchor M ι' (l ⋙ fixed)).map f.toLoc).toFunctor :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (Functor.associator L x.fst.of (M.map f.toLoc).toFunctor).symm) (Iso.refl _) (by
      apply Core.hom_ext
      ext i
      change (𝟙 _) ≫
          (fixedIdentification ι' ((l ⋙ fixed) ⋙ (M.map (anchor.arrow T).toLoc).toFunctor)
            (((basedBareDiagramCompletionFamily anchor M ι' (l ⋙ fixed)).map f.toLoc).toFunctor.obj
              ((basedDiagramShapeRestriction anchor M ι fixed ι' L l e S).obj x))).hom.app i =
        (fixedIdentification ι' ((l ⋙ fixed) ⋙ (M.map (anchor.arrow T).toLoc).toFunctor)
          ((basedDiagramShapeRestriction anchor M ι fixed ι' L l e T).obj
            (((basedBareDiagramCompletionFamily anchor M ι fixed).map f.toLoc).toFunctor.obj x))).hom.app i ≫ (𝟙 _)
      rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
        basedBareDiagramCompletionFamily_identification, basedDiagramShapeRestriction_identification,
        basedDiagramShapeRestriction_identification, basedBareDiagramCompletionFamily_identification,
        basedDiagramCompletion_edge,
        basedDiagramPoint_inverse_component, basedDiagramPoint_inverse_component]
      change (M.map f.toLoc).toFunctor.map (_ ≫ _) ≫ _ =
        (M.map f.toLoc).toFunctor.map _ ≫ ((M.map f.toLoc).toFunctor.map _ ≫ _)
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Category.assoc]
      rfl)) (by
        intro x y β
        apply CategoricalPullback.hom_ext
        · apply Core.hom_ext
          ext i
          change (M.map f.toLoc).toFunctor.map (β.fst.iso.hom.app (L.obj i)) ≫ (𝟙 _) =
            (𝟙 _) ≫ (M.map f.toLoc).toFunctor.map (β.fst.iso.hom.app (L.obj i))
          rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
        · change (_ : (x.snd : Discrete PUnit.{1}) ⟶ (y.snd : Discrete PUnit.{1})) = _
          exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd y.snd) _ _)

/-- Fixed-shape restriction is a genuine comparison of the same actual coefficient completion families, including both coherence equations. -/
def basedDiagramShapeFamilyComparison :
    FamilyComparison (basedBareDiagramCompletionFamily anchor M ι fixed)
      (basedBareDiagramCompletionFamily anchor M ι' (l ⋙ fixed)) where
  app S := basedDiagramShapeRestriction anchor M ι fixed ι' L l e S
  naturality f := basedDiagramShapeNaturality anchor M ι fixed ι' L l e f
  unit S x := by
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      ext i
      change (𝟙 _) ≫
          (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J').mapId (.mk S))).hom.app
            ((basedDiagramShapeRestriction anchor M ι fixed ι' L l e S).obj x).fst).iso.hom.app i) =
        (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J).mapId (.mk S))).hom.app x.fst).iso.hom.app (L.obj i))
      rw [diagramGroupoidFamily_unit_component, diagramGroupoidFamily_unit_component]
      exact CategoryTheory.Category.id_comp _
    · change (_ : (x.snd : Discrete PUnit.{1}) ⟶ (x.snd : Discrete PUnit.{1})) = _
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd x.snd) _ _
  composition {S T U} f g x := by
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      ext i
      change (𝟙 _) ≫
          (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J').mapComp f.toLoc g.toLoc)).hom.app
            ((basedDiagramShapeRestriction anchor M ι fixed ι' L l e S).obj x).fst).iso.hom.app i) =
        (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J).mapComp f.toLoc g.toLoc)).hom.app x.fst).iso.hom.app (L.obj i)) ≫
          (𝟙 _) ≫ (M.map g.toLoc).toFunctor.map (𝟙 _)
      rw [diagramGroupoidFamily_comp_component, diagramGroupoidFamily_comp_component]
      simp only [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
      exact (CategoryTheory.Category.comp_id _).symm
    · change (_ : (x.snd : Discrete PUnit.{1}) ⟶ (x.snd : Discrete PUnit.{1})) = _
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd x.snd) _ _


end SHIGURE.ConstrainedChanges
end

end

/-! # Shape restriction of the actual original evaluated record family -/

section

universe b hb j hj k hk j' hj' k' hk' u v c hc e w
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section OriginalEndpointReadout
variable {B : Type b} [Category.{hb} B] (anchor : CompletionCoefficientAnchor B)
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ M.obj (.mk anchor.base))
  (H : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  [∀ S : B, IsGroupoid (H.obj (.mk S))]
  (readout : FamilyComparison H (diagramGroupoidFamily M J))

/-- Use the original admitted-record groupoid in the coefficient-indexed shape comparison. -/
local instance originalCompletionShapeRecordGroupoid (S : B) : Groupoid (H.obj (.mk S)) :=
  @Groupoid.ofIsGroupoid (H.obj (.mk S)) (Cat.str (H.obj (.mk S))) inferInstance

/-- Reading the original admitted completion and its fixed identification
is pseudonatural before imposing any evaluation or changing any shape. -/
def basedOriginalCompletionReadout :
    FamilyComparison (basedDiagramRecordEndpointFamily anchor M H readout ι fixed)
      (basedBareDiagramCompletionFamily anchor M ι fixed) where
  app S := originalDiagramRecordCompletionReader ι
    (fixed ⋙ (M.map (anchor.arrow S).toLoc).toFunctor) (readout.app S)
  naturality {S T} f := NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    ((readout.naturality f).app x.fst) (Iso.refl _) (by
      let restr := diagramRestrictionFamilyComparison M J ι
      let point := basedCompletionRealizationPoint anchor (diagramGroupoidFamily M K) (Core.mk fixed)
      let first := (restr.app T).map ((readout.naturality f).hom.app x.fst)
      let middle := (restr.naturality f).hom.app ((readout.app S).obj x.fst)
      let tail := ((diagramGroupoidFamily M K).map f.toLoc).toFunctor.map x.iso.hom ≫
        (point.naturality f).inv.app x.snd
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
      change first ≫ (middle ≫ tail) = (first ≫ middle) ≫ tail
      exact (Category.assoc first middle tail).symm)) (by
        intro x y β
        apply CategoricalPullback.hom_ext
        · exact (readout.naturality f).hom.naturality β.fst
        · change (_ : (_ : Discrete PUnit.{1}) ⟶ (_ : Discrete PUnit.{1})) = _
          exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _)
  unit S x := by
    apply CategoricalPullback.hom_ext
    · exact readout.unit S x.fst
    · change (_ : (_ : Discrete PUnit.{1}) ⟶ (_ : Discrete PUnit.{1})) = _
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _
  composition f g x := by
    apply CategoricalPullback.hom_ext
    · exact readout.composition f g x.fst
    · change (_ : (_ : Discrete PUnit.{1}) ⟶ (_ : Discrete PUnit.{1})) = _
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

end OriginalEndpointReadout

section EvaluatedShape
variable {B : Type b} [Category.{hb} B] (anchor : CompletionCoefficientAnchor B)
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K] (ι : K ⥤ J)
  (fixed : K ⥤ M.obj (.mk (anchor.base)))
  (H : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c})
  [∀ S : B, IsGroupoid (H.obj (.mk S))]
  (readout : FamilyComparison H (diagramGroupoidFamily M J))
  {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (square : l ⋙ ι ≅ ι' ⋙ L)
  (E : B ⥤ Type e) (W : B ⥤ Type w)
  (evaluation : FamilyComparison
    (basedDiagramRecordEndpointFamily anchor M H readout ι fixed)
    (discreteValueFamily E))
  (selector : FamilyComparison (discreteValueFamily W) (discreteValueFamily E))

/-- Restrict the actual completion of every original evaluated admitted
record. The domain is the same coefficient-indexed pullback of the original
record, fixed identification and arbitrary selector used in the joint driver. -/
def originalEvaluatedCompletionShapeReadout :
    FamilyComparison
      (twoPullbackFamily
        (basedDiagramRecordEndpointFamily anchor M H readout ι fixed)
        (discreteValueFamily W) (discreteValueFamily E) evaluation selector)
      (basedBareDiagramCompletionFamily anchor M ι' (l ⋙ fixed)) :=
  ((twoPullbackFirstProjection _ _ _ evaluation selector).comp
    (basedOriginalCompletionReadout anchor M ι fixed H readout)).comp
    (basedDiagramShapeFamilyComparison anchor M ι fixed ι' L l square)

end EvaluatedShape
end SHIGURE.ConstrainedChanges
end

end
