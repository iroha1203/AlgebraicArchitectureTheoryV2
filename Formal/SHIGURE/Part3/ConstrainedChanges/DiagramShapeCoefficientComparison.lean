import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramFamilyMeaningComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionShapeRestriction

/-! # Shape restriction with the original coefficient and meaning comparisons

The existing strong restriction of diagram families and D1's shape/meaning
isomorphism satisfy the full modification square. It is checked on every
original vertex, retaining every ordinary edge and whole comparison.

Implementation notes: no second restriction family or diagram category is
constructed. The coefficient-completion map is compared to the existing D1
postcomposition followed by its actual fixed-diagram comparison. This bridge
allows D1's shape, identity and composition comparisons to consume the same
actual coefficient-family transport, rather than a parallel substitute.
-/

universe b hb j hj k hk u v r a ha j' hj' k' hk' j'' hj'' k'' hk''
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section ShapeMeaningSquare
variable {B : Type b} [Category.{hb} B]
  {M N : Pseudofunctor (LocallyDiscrete B) Cat.{v,u}}
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (L : K ⥤ J) (α : FamilyComparison M N)

/-- The actual shape/meaning comparison satisfies the coefficient modification equation on the whole diagram core. -/
theorem diagramShapeMeaning_modification {b c : B} (f : b ⟶ c)
    (D : Core (J ⥤ M.obj (.mk b))) :
    (diagramFamilyShapeMeaningIso J L α c).hom.app
        (((diagramGroupoidFamily M J).map f.toLoc).toFunctor.obj D) ≫
      (((diagramRestrictionFamilyComparison M J L).comp (diagramFamilyComparison K α)).naturality f).hom.app D =
    (((diagramFamilyComparison J α).comp (diagramRestrictionFamilyComparison N J L)).naturality f).hom.app D ≫
      ((diagramGroupoidFamily N K).map f.toLoc).toFunctor.map
        ((diagramFamilyShapeMeaningIso J L α b).hom.app D) := by
  apply Core.hom_ext
  apply NatTrans.ext
  funext i
  change (𝟙 _) ≫ ((α.app c).map (𝟙 _) ≫ (α.naturality f).hom.app (D.of.obj (L.obj i))) =
    ((α.naturality f).hom.app (D.of.obj (L.obj i)) ≫ (𝟙 _)) ≫
      (N.map f.toLoc).toFunctor.map (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact (CategoryTheory.Category.comp_id _).symm

/-- Reading the same square at each vertex recovers the original coefficient/context χ. -/
theorem diagramShapeMeaning_original_interchange {b c : B} (f : b ⟶ c)
    (D : Core (J ⥤ M.obj (.mk b))) (i : K) :
    ((((diagramRestrictionFamilyComparison M J L).comp
      (diagramFamilyComparison K α)).naturality f).hom.app D).iso.hom.app i =
      (α.naturality f).hom.app (D.of.obj (L.obj i)) := by
  change (α.app c).map (𝟙 _) ≫ (α.naturality f).hom.app (D.of.obj (L.obj i)) = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]

end ShapeMeaningSquare

/-- Read a D1 meaning transport followed by its specified fixed change without expanding a concrete coefficient pseudofunctor. -/
private theorem diagramPostcomposeChangeFixed_identification
    {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
    {A : Type u} [Category.{v} A] {B : Type a} [Category.{ha} B]
    (ι : K ⥤ J) (d : K ⥤ A) (F : A ⥤ B) {d' : K ⥤ B} (δ : d ⋙ F ≅ d')
    (x : DiagramCompletion ι d) (i : K) :
    (fixedIdentification ι d' ((diagramCompletionPostcompose ι d F ⋙
      diagramCompletionChangeFixed ι δ).obj x)).hom.app i =
      F.map ((fixedIdentification ι d x).hom.app i) ≫ δ.hom.app i := by
  change (fixedIdentification ι (d ⋙ F) ((diagramCompletionPostcompose ι d F).obj x)).hom.app i ≫
    δ.hom.app i = _
  rw [diagramCompletionPostcompose_fixed]

section CoefficientCompletionBridge
variable {R : Type r} [CommRing R]
  (M : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (fixed : K ⥤ M.obj (.mk (CommAlgCat.of R R)))

/-- The actual coefficient-family map is D1 postcomposition followed by the inverse original coefficient point comparison. -/
def coefficientDiagramCompletionTransportComparison {S T : CommAlgCat.{r} R} (f : S ⟶ T) :
    ((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor ≅
      diagramCompletionPostcompose ι
          (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (M.map f.toLoc).toFunctor ⋙
        diagramCompletionChangeFixed ι
          (coefficientRealizationComparison (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
    simp only [CategoryTheory.Functor.map_id, Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply Core.hom_ext
    ext i
    change (fixedIdentification ι (fixed ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor)
      ((diagramCompletionPostcompose ι
        (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) (M.map f.toLoc).toFunctor ⋙
        diagramCompletionChangeFixed ι
          (coefficientRealizationComparison (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso).obj x)).hom.app i =
      (fixedIdentification ι (fixed ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor)
        (((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor.obj x)).hom.app i
    rw [diagramPostcomposeChangeFixed_identification, coefficientDiagramCompletionFamily_identification])) (by
        intro x y β
        apply CategoricalPullback.hom_ext
        · change _ ≫ (𝟙 _) = (𝟙 _) ≫ _
          rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
          apply Core.hom_ext
          ext i
          rw [coefficientDiagramCompletionFamily_comparison]
          change _ = ((diagramCompletionPostcompose ι
            (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)
            (M.map f.toLoc).toFunctor).map β).fst.iso.hom.app i
          rw [diagramCompletionPostcompose_map]
        · change (_ : (x.snd : Discrete PUnit.{1}) ⟶ (y.snd : Discrete PUnit.{1})) = _
          exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd y.snd) _ _)

/-- The transport bridge changes no actual diagram component or comparison state. -/
theorem coefficientDiagramCompletionTransportComparison_component {S T : CommAlgCat.{r} R}
    (f : S ⟶ T)
    (x : DiagramCompletion ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)) (i : J) :
    (((coefficientDiagramCompletionTransportComparison M ι fixed f).hom.app x).fst.iso.hom.app i) =
      𝟙 ((M.map f.toLoc).toFunctor.obj (x.fst.of.obj i)) := rfl

/-- Evaluate a flexible original compositor on one original diagram vertex, using the accepted opaque compositor readout. -/
private theorem diagramFlexibleComposition_component {S T U : CommAlgCat.{r} R}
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
private theorem coefficientDiagramPoint_component {S T : CommAlgCat.{r} R} (f : S ⟶ T) (i : K) :
    ((coefficientRealizationComparison (diagramGroupoidFamily M K) (Core.mk fixed) f).hom.iso.app i) =
      coefficientRealizationComparison M (fixed.obj i) f := by
  apply Iso.ext
  exact diagramFlexibleComposition_component M
    (coefficientStructureMap S) f (coefficientStructureMap T) (coefficientStructureMap_comp f) (Core.mk fixed) i

/-- Core inclusion reads the inverse of an arbitrary Core isomorphism without assuming its stored inverse is definitional. -/
private theorem coreIsomorphism_inverse {C : Type a} [Category.{ha} C]
    {X Y : Core C} (q : X ≅ Y) : q.inv.iso.hom = q.hom.iso.inv := by
  have h : (Core.inclusion C).mapIso q = q.hom.iso := by
    apply Iso.ext
    rfl
  exact congrArg Iso.inv h

/-- Inverse fixed-point comparisons likewise retain the original inverse semantic comparison. -/
private theorem coefficientDiagramPoint_inverse_component {S T : CommAlgCat.{r} R}
    (f : S ⟶ T) (i : K) :
    (coefficientRealizationComparison (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso.hom.app i =
      (coefficientRealizationComparison M (fixed.obj i) f).inv := by
  rw [coreIsomorphism_inverse]
  change ((coefficientRealizationComparison (diagramGroupoidFamily M K) (Core.mk fixed) f).hom.iso.app i).inv = _
  exact congrArg Iso.inv (coefficientDiagramPoint_component M fixed f i)

/-- Read one coefficient-transformed edge as a native morphism, avoiding dependent rewriting of the whole functor. -/
private theorem coefficientDiagramCompletion_edge {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : DiagramCompletion ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor))
    {i n : J} (a : i ⟶ n) :
    (((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor.obj x).fst.of.map a =
      (M.map f.toLoc).toFunctor.map (x.fst.of.map a) := rfl

variable {J' : Type j'} [Category.{hj'} J'] {K' : Type k'} [Category.{hk'} K']
  (ι' : K' ⥤ J') (L : J' ⥤ J) (l : K' ⥤ K) (e : l ⋙ ι ≅ ι' ⋙ L)

/-- Actual fixed-shape-square restriction in every coefficient fiber; D1 supplies all diagram and fixed-identification data. -/
def coefficientDiagramShapeRestriction (S : CommAlgCat.{r} R) :
    (coefficientDiagramCompletionFamily M ι fixed).obj (.mk S) ⥤
      (coefficientDiagramCompletionFamily M ι' (l ⋙ fixed)).obj (.mk S) :=
  diagramCompletionShapeRestriction ι ι' L l e
    (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)

/-- The entire ordinary diagram restricts along L, retaining all noninvertible edges. -/
theorem coefficientDiagramShapeRestriction_diagram (S : CommAlgCat.{r} R)
    (x : (coefficientDiagramCompletionFamily M ι fixed).obj (.mk S)) :
    ((coefficientDiagramShapeRestriction M ι fixed ι' L l e S).obj x).fst.of = L ⋙ x.fst.of := rfl

/-- Every original comparison is restricted as a whole natural isomorphism. -/
theorem coefficientDiagramShapeRestriction_comparison (S : CommAlgCat.{r} R)
    {x y : (coefficientDiagramCompletionFamily M ι fixed).obj (.mk S)} (β : x ⟶ y) :
    ((coefficientDiagramShapeRestriction M ι fixed ι' L l e S).map β).fst.iso =
      Functor.isoWhiskerLeft L β.fst.iso := rfl

/-- The shape square transports the original fixed α by the original inverse shape component. -/
theorem coefficientDiagramShapeRestriction_identification (S : CommAlgCat.{r} R)
    (x : (coefficientDiagramCompletionFamily M ι fixed).obj (.mk S)) (i : K') :
    (fixedIdentification ι' ((l ⋙ fixed) ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)
      ((coefficientDiagramShapeRestriction M ι fixed ι' L l e S).obj x)).hom.app i =
      x.fst.of.map (e.inv.app i) ≫
        (fixedIdentification ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) x).hom.app (l.obj i) :=
  diagramCompletionShapeRestriction_fixed ι ι' L l e _ x i

/-- The actual coefficient/shape comparison retains all diagram and fixed-identification components; its χ is generated from M. -/
def coefficientDiagramShapeNaturality {S T : CommAlgCat.{r} R} (f : S ⟶ T) :
    ((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor ⋙
        coefficientDiagramShapeRestriction M ι fixed ι' L l e T ≅
      coefficientDiagramShapeRestriction M ι fixed ι' L l e S ⋙
        ((coefficientDiagramCompletionFamily M ι' (l ⋙ fixed)).map f.toLoc).toFunctor :=
  NatIso.ofComponents (fun x => CategoricalPullback.mkIso
    (Core.isoMk (Functor.associator L x.fst.of (M.map f.toLoc).toFunctor).symm) (Iso.refl _) (by
      apply Core.hom_ext
      ext i
      change (𝟙 _) ≫
          (fixedIdentification ι' ((l ⋙ fixed) ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor)
            (((coefficientDiagramCompletionFamily M ι' (l ⋙ fixed)).map f.toLoc).toFunctor.obj
              ((coefficientDiagramShapeRestriction M ι fixed ι' L l e S).obj x))).hom.app i =
        (fixedIdentification ι' ((l ⋙ fixed) ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor)
          ((coefficientDiagramShapeRestriction M ι fixed ι' L l e T).obj
            (((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor.obj x))).hom.app i ≫ (𝟙 _)
      rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
        coefficientDiagramCompletionFamily_identification, coefficientDiagramShapeRestriction_identification,
        coefficientDiagramShapeRestriction_identification, coefficientDiagramCompletionFamily_identification,
        coefficientDiagramCompletion_edge,
        coefficientDiagramPoint_inverse_component, coefficientDiagramPoint_inverse_component]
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
def coefficientDiagramShapeFamilyComparison :
    FamilyComparison (coefficientDiagramCompletionFamily M ι fixed)
      (coefficientDiagramCompletionFamily M ι' (l ⋙ fixed)) where
  app S := coefficientDiagramShapeRestriction M ι fixed ι' L l e S
  naturality f := coefficientDiagramShapeNaturality M ι fixed ι' L l e f
  unit S x := by
    apply CategoricalPullback.hom_ext
    · apply Core.hom_ext
      ext i
      change (𝟙 _) ≫
          (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J').mapId (.mk S))).hom.app
            ((coefficientDiagramShapeRestriction M ι fixed ι' L l e S).obj x).fst).iso.hom.app i) =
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
            ((coefficientDiagramShapeRestriction M ι fixed ι' L l e S).obj x).fst).iso.hom.app i) =
        (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J).mapComp f.toLoc g.toLoc)).hom.app x.fst).iso.hom.app (L.obj i)) ≫
          (𝟙 _) ≫ (M.map g.toLoc).toFunctor.map (𝟙 _)
      rw [diagramGroupoidFamily_comp_component, diagramGroupoidFamily_comp_component]
      simp only [CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
      exact (CategoryTheory.Category.comp_id _).symm
    · change (_ : (x.snd : Discrete PUnit.{1}) ⟶ (x.snd : Discrete PUnit.{1})) = _
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom x.snd x.snd) _ _

/-- Shape identities use the actual D1 identity comparison on the coefficient fiber, including its original fixed diagram. -/
def coefficientDiagramShapeIdentity (S : CommAlgCat.{r} R) :
    coefficientDiagramShapeRestriction M ι fixed ι (𝟭 J) (𝟭 K)
        (Functor.leftUnitor ι ≪≫ (Functor.rightUnitor ι).symm) S ⋙
      diagramCompletionChangeFixed ι (Functor.leftUnitor
        (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)) ≅
      𝟭 ((coefficientDiagramCompletionFamily M ι fixed).obj (.mk S)) :=
  diagramCompletionShapeRestrictionId ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)

variable {J'' : Type j''} [Category.{hj''} J''] {K'' : Type k''} [Category.{hk''} K'']
  (ι'' : K'' ⥤ J'') (P : J'' ⥤ J') (p : K'' ⥤ K') (e' : p ⋙ ι' ≅ ι'' ⋙ P)

/-- Composite shape restrictions use D1's complete comparison, retaining all fixed data and all original comparison arrows. -/
def coefficientDiagramShapeComposition (S : CommAlgCat.{r} R) :
    coefficientDiagramShapeRestriction M ι fixed ι'' (P ⋙ L) (p ⋙ l)
        (diagramShapeSquareComp ι ι' ι'' L l e P p e') S ⋙
      diagramCompletionChangeFixed ι'' (Functor.associator p l
        (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)) ≅
    coefficientDiagramShapeRestriction M ι fixed ι' L l e S ⋙
      coefficientDiagramShapeRestriction M ι' (l ⋙ fixed) ι'' P p e' S :=
  diagramCompletionShapeRestrictionComp ι ι' ι'' L l e P p e'
    (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)

end CoefficientCompletionBridge
end SHIGURE.ConstrainedChanges
