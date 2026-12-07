import Formal.SHIGURE.Part3.ConstrainedChanges.DiagramCompletionPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PointedCoefficientFamily

/-! # Actual coefficient families of arbitrary-shape diagram completions

Theorem 8.12's arbitrary J-diagram groupoids inherit their weak transport
from the actual semantic pseudofunctor at every vertex. D1's actual
postcomposition/restriction comparison supplies fixed-shape naturality.
A single fixed diagram over R is extended by the original coefficient
structure maps, so no completed fixed-diagram family or native χ is input.

Implementation notes: functor-category postcomposition and Core are the
existing mathlib constructions. All three coherence laws are read at each
original vertex from the original semantic pseudofunctor. The completion
family is the existing twoPullbackFamily with the original D1 restriction
comparison and the generated coefficientRealizationPoint.
-/

universe j hj k hk u v w z t ht b hb r
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section DiagramTransport
variable (J : Type j) [Category.{hj} J]
  {A : Type u} [Category.{v} A] {A' : Type w} [Category.{z} A']

/-- Actual meaning transport acts on the complete diagram and every original natural-isomorphism comparison. -/
def diagramMeaningTransport (H : A ⥤ A') : Core (J ⥤ A) ⥤ Core (J ⥤ A') :=
  ((CategoryTheory.Functor.whiskeringRight J A A').obj H).core

/-- The original natural meaning comparison acts at each original diagram vertex. -/
def diagramMeaningTransportIso {H H' : A ⥤ A'} (e : H ≅ H') :
    diagramMeaningTransport J H ≅ diagramMeaningTransport J H' :=
  ((CategoryTheory.Functor.whiskeringRight J A A').mapIso e).core

/-- Identity meaning transport fixes the whole actual diagram comparison groupoid. -/
def diagramMeaningTransportId : diagramMeaningTransport J (𝟭 A) ≅ 𝟭 (Core (J ⥤ A)) := Iso.refl _

/-- Composite transport uses the same complete functor-category postcomposition. -/
def diagramMeaningTransportComp {A'' : Type t} [Category.{ht} A''] (H : A ⥤ A') (L : A' ⥤ A'') :
    diagramMeaningTransport J (H ⋙ L) ≅ diagramMeaningTransport J H ⋙ diagramMeaningTransport J L := Iso.refl _

/-- Every original ordinary edge is the actual image under the meaning functor. -/
theorem diagramMeaningTransport_edge (H : A ⥤ A') (D : Core (J ⥤ A)) {i l : J} (f : i ⟶ l) :
    ((diagramMeaningTransport J H).obj D).of.map f = H.map (D.of.map f) := rfl

end DiagramTransport

section DiagramFamily
variable {B : Type b} [Category.{hb} B]
  (M : Pseudofunctor (LocallyDiscrete B) Cat.{v,u})
  (J : Type j) [Category.{hj} J]

/-- The actual semantic family induces the full arbitrary-J diagram groupoid family, with coherence generated pointwise. -/
def diagramGroupoidFamily : Pseudofunctor (LocallyDiscrete B) Cat.{max j v, max j hj u v} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (Core (J ⥤ M.obj (.mk b))))
    (fun f => (diagramMeaningTransport J (M.map f.toLoc).toFunctor).toCatHom)
    (fun b => Cat.Hom.isoMk (diagramMeaningTransportIso J (Cat.Hom.toNatIso (M.mapId (.mk b))) ≪≫
      diagramMeaningTransportId J))
    (fun f g => Cat.Hom.isoMk (diagramMeaningTransportIso J (Cat.Hom.toNatIso (M.mapComp f.toLoc g.toLoc)) ≪≫
      diagramMeaningTransportComp J _ _)) ?_ ?_ ?_
  · intro b₀ b₁ b₂ b₃ f g h
    have law := M.map₂_associator f.toLoc g.toLoc h.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext D
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [diagramMeaningTransportIso, diagramMeaningTransportComp, diagramMeaningTransport,
      Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (D.of.obj i)) law.symm
  · intro b₀ b₁ f
    have law := M.map₂_left_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext D
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [diagramMeaningTransportIso, diagramMeaningTransportId, diagramMeaningTransportComp, diagramMeaningTransport,
      Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (D.of.obj i)) law.symm
  · intro b₀ b₁ f
    have law := M.map₂_right_unitor f.toLoc
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext D
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    simpa [diagramMeaningTransportIso, diagramMeaningTransportId, diagramMeaningTransportComp, diagramMeaningTransport,
      Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] using
      congrArg (fun η => η.toNatTrans.app (D.of.obj i)) law.symm

/-- The family fiber is the complete actual functor-category core at the original coefficient object. -/
theorem diagramGroupoidFamily_obj (b : B) :
    (diagramGroupoidFamily M J).obj (.mk b) = Cat.of (Core (J ⥤ M.obj (.mk b))) := rfl

/-- The actual family unit is the original semantic unit at each diagram vertex. -/
theorem diagramGroupoidFamily_unit_component (b : B) (D : Core (J ⥤ M.obj (.mk b))) (i : J) :
    (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J).mapId (.mk b))).hom.app D).iso.hom.app i) =
      (M.mapId (.mk b)).hom.toNatTrans.app (D.of.obj i) := by
  change (M.mapId (.mk b)).hom.toNatTrans.app (D.of.obj i) ≫ (𝟙 _) = _
  exact Category.comp_id _

/-- The actual family compositor is the original semantic compositor at each original vertex. -/
theorem diagramGroupoidFamily_comp_component {b₀ b₁ b₂ : B} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂)
    (D : Core (J ⥤ M.obj (.mk b₀))) (i : J) :
    (((Cat.Hom.toNatIso ((diagramGroupoidFamily M J).mapComp f.toLoc g.toLoc)).hom.app D).iso.hom.app i) =
      (M.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (D.of.obj i) := by
  change (M.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (D.of.obj i) ≫ (𝟙 _) = _
  exact Category.comp_id _

variable {K : Type k} [Category.{hk} K] (ι : K ⥤ J)

/-- D1's actual shape/meaning comparison, with both family coherence equations generated from its vertex components. -/
def diagramRestrictionFamilyComparison : FamilyComparison (diagramGroupoidFamily M J) (diagramGroupoidFamily M K) where
  app _ := diagramRestriction ι
  naturality f := diagramPostcomposeRestrictionIso ι (M.map f.toLoc).toFunctor
  unit b D := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (𝟙 _) ≫ ((M.mapId (.mk b)).hom.toNatTrans.app (D.of.obj (ι.obj i)) ≫ (𝟙 _)) =
      (M.mapId (.mk b)).hom.toNatTrans.app (D.of.obj (ι.obj i)) ≫ (𝟙 _)
    exact Category.id_comp _
  composition f g D := by
    apply Core.hom_ext
    apply NatTrans.ext
    funext i
    change (𝟙 _) ≫ ((M.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (D.of.obj (ι.obj i)) ≫ (𝟙 _)) =
      ((M.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (D.of.obj (ι.obj i)) ≫ (𝟙 _)) ≫ (𝟙 _) ≫
        (M.map g.toLoc).toFunctor.map (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact (CategoryTheory.Category.comp_id _).symm

end DiagramFamily

section OriginalFixedCoefficientDiagram
variable {R : Type r} [CommRing R]
  (M : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} R)) Cat.{v,u})
  {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (ι : K ⥤ J) (fixed : K ⥤ M.obj (.mk (CommAlgCat.of R R)))

/-- Generate the actual completion family from one original coefficient-R fixed diagram, with no supplied fixed-family certificate. -/
def coefficientDiagramCompletionFamily :=
  twoPullbackFamily (diagramGroupoidFamily M J) (terminalGroupoidFamily (B := CommAlgCat.{r} R))
    (diagramGroupoidFamily M K) (diagramRestrictionFamilyComparison M J ι)
    (coefficientRealizationPoint (diagramGroupoidFamily M K) (Core.mk fixed))

/-- Every coefficient fiber is the actual D1 completion groupoid of the original fixed diagram extended along its structure map. -/
theorem coefficientDiagramCompletionFamily_obj (S : CommAlgCat.{r} R) :
    (coefficientDiagramCompletionFamily M ι fixed).obj (.mk S) =
      Cat.of (DiagramCompletion ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)) := rfl

/-- Coefficient transport keeps the whole actual diagram, including every noninvertible ordinary edge. -/
theorem coefficientDiagramCompletionFamily_diagram {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : DiagramCompletion ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)) :
    (((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor.obj x).fst.of =
      x.fst.of ⋙ (M.map f.toLoc).toFunctor := rfl

/-- All actual comparison components follow the original coefficient functor at each vertex. -/
theorem coefficientDiagramCompletionFamily_comparison {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    {x y : DiagramCompletion ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)} (β : x ⟶ y) :
    ((((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor.map β).fst.iso) =
      CategoryTheory.Functor.isoWhiskerRight β.fst.iso (M.map f.toLoc).toFunctor := rfl

/-- The original fixed α is mapped by the actual coefficient functor, then composed with the inverse original coefficient comparison. -/
theorem coefficientDiagramCompletionFamily_identification {S T : CommAlgCat.{r} R} (f : S ⟶ T)
    (x : DiagramCompletion ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor)) (i : K) :
    (fixedIdentification ι (fixed ⋙ (M.map (coefficientStructureMap T).toLoc).toFunctor)
      (((coefficientDiagramCompletionFamily M ι fixed).map f.toLoc).toFunctor.obj x)).hom.app i =
      (M.map f.toLoc).toFunctor.map
          ((fixedIdentification ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) x).hom.app i) ≫
        (coefficientRealizationComparison (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso.hom.app i := by
  change (𝟙 _) ≫ ((M.map f.toLoc).toFunctor.map
    ((fixedIdentification ι (fixed ⋙ (M.map (coefficientStructureMap S).toLoc).toFunctor) x).hom.app i) ≫
      (coefficientRealizationComparison (diagramGroupoidFamily M K) (Core.mk fixed) f).inv.iso.hom.app i) = _
  rw [Category.id_comp]

end OriginalFixedCoefficientDiagram
end SHIGURE.ConstrainedChanges
