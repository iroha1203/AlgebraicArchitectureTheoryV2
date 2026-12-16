import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisFull
import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisRestore
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionFaces

/-! # Equivalence after choosing the first direction of Theorem 10.6

## Implementation notes

The identification between the reassembled and input objects is
the identity on local objects. Checking its horizontal and vertical
equations separately avoids an equality of dependent families of
objects when only a specified identification is needed.
-/

noncomputable section
namespace SHIGURE.Transition.Residual
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C]
  {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {r s : ∀ i, C ⥤ E i}
  {J : ∀ i j : I, i ≠ j → Type g} [∀ i j ne, Category.{h} (J i j ne)]
  (V : ∀ i, ObjectProperty (Data (r i) (s i)))
  (W : ∀ i j ne, Face (r i) (s i) (r j) (s j) (J i j ne)) (i : I)

/-- The local identity respects the chosen direction and the entire complement. -/
def reselect (X : Separated V W i) : (select V W i).obj (restore X) ≅ X := by
  refine Grid.identify (X := (select V W i).obj (restore X)) (Y := X) (Iso.refl _) ?_ ?_
  · change (r i).map (𝟙 _) ≫ X.obj.θ.hom = (restoreEdge X i).hom ≫ (s i).map (𝟙 _)
    rw [restoreEdge_self, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]
  · funext j
    change (r j.val).map (𝟙 _) ≫ (Pi.isoApp X.obj.η j).hom =
      (restoreEdge X j.val).hom ≫ (s j.val).map (𝟙 _)
    rw [restoreEdge_rest X j, Functor.map_id, Functor.map_id, Category.id_comp, Category.comp_id]

/-- The reassembly does not change the markings on local objects. -/
theorem reselect_app (X : Separated V W i) : (reselect V W i X).hom.hom.app = 𝟙 _ := rfl

/-- Any choice of first direction presents the original category. -/
theorem select_equiv : (select V W i).IsEquivalence where
  full := (selectFullyFaithful V W i).full
  faithful := (selectFullyFaithful V W i).faithful
  essSurj := ⟨fun X => ⟨restore X, ⟨reselect V W i X⟩⟩⟩

end SHIGURE.Transition.Residual
