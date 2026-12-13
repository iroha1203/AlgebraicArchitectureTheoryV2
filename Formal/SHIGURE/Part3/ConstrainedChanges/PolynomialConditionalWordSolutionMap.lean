import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-! # Evaluating a comparison over the original records

## Implementation notes

Pull the evaluation square back along the comparison of records.
The map on the subset and the map on its membership data are
identical along both routes.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A B C E E' : Type*} [Groupoid A] [Groupoid B] [Groupoid C]
    (source : A ⥤ Discrete E) (dest : C ⥤ Discrete E') (q : E → E')
    (V : Set E) (V' : Set E') (allowed : ∀ x, x ∈ V → q x ∈ V')
local notation "value" => Discrete.functor (fun x : E => Discrete.mk (q x))
local notation "witness" => Discrete.functor
  (fun x : V => Discrete.mk
    (Subtype.mk (q (Subtype.val x)) (allowed (Subtype.val x) (Subtype.property x)) : V'))
variable (L : B ⥤ C) (X : A ⥤ B) (Y : A ⥤ C) (cell : X ⋙ L ≅ Y)
    (square : Y ⋙ dest ≅ source ⋙ Discrete.functor (fun x : E => Discrete.mk (q x)))

/-- Construction 8.8. Transport the solution along the chosen
presentation by the actual map of evaluations and subsets. -/
def wordSolutionMap :
    EvaluatedFiber source V ⥤ EvaluatedFiber (L ⋙ dest) V' :=
  pullbackMap X value witness ((Functor.associator X L dest).symm ≪≫
    Functor.isoWhiskerRight cell dest ≪≫ square) (Iso.refl _)

/-- Corollary 8.9. The comparison of presentations lifts to
(8.1) and keeps its action on every original record. -/
def wordSolutionComparison :
    wordSolutionMap source dest q V V' allowed L X Y cell square ⋙
        (pullbackMap L (𝟭 _) (𝟭 _) (Iso.refl _) (Iso.refl _) :
          EvaluatedFiber (L ⋙ dest) V' ⥤ EvaluatedFiber dest V') ≅
      (pullbackMap Y value witness square (Iso.refl _) :
        EvaluatedFiber source V ⥤ EvaluatedFiber dest V') :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso (cell.app x.fst) (Iso.refl _) (Subsingleton.elim _ _)) (by
      intro x y f
      apply CategoricalPullback.hom_ext
      · exact cell.hom.naturality f.fst
      · apply Subsingleton.elim)

end SHIGURE.ConstrainedChanges
