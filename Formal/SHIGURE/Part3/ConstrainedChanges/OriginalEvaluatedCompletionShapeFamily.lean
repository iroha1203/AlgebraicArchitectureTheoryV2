import Formal.SHIGURE.Part3.ConstrainedChanges.BasedCompletionShapeComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalCompletionRecordSelector

/-! # Shape restriction of the actual original evaluated record family -/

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

local instance originalShapeRecordGroupoid (S : B) : Groupoid (H.obj (.mk S)) :=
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
