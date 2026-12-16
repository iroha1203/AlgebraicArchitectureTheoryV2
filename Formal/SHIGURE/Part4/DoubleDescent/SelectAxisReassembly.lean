import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisEquivalence

/-! # Reassembling local maps in Theorem 10.6

## Implementation notes

The abstract inverse of selection would choose arbitrary preimages.
Use the explicit restoration instead. This leaves the underlying
family and all its maps fixed for comparison with the next direction.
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

/-- Restore maps by retaining the given family and checking the square
at its selected and unselected indices. -/
def reassemble : Separated V W i ⥤ (valid V W).FullSubcategory where
  obj := restore
  map {X Y} f := ObjectProperty.homMk ⟨f.hom.app, by
    funext j
    change (r j).map f.hom.app ≫ (restoreEdge Y j).hom =
      (restoreEdge X j).hom ≫ (s j).map f.hom.app
    by_cases h : j = i
    · subst j
      rw [restoreEdge_self, restoreEdge_self]
      exact f.hom.hor
    rw [restoreEdge_rest Y ⟨j, h⟩, restoreEdge_rest X ⟨j, h⟩]
    exact congrFun f.hom.ver ⟨j, h⟩⟩

/-- All local maps are unchanged by reassembly. -/
theorem reassemble_map {X Y : Separated V W i} (f : X ⟶ Y) :
    ((reassemble V W i).map f).hom.app = f.hom.app := rfl

/-- The local identities are natural for the complete category of maps. -/
def reselectIso : reassemble V W i ⋙ select V W i ≅ 𝟭 _ :=
  NatIso.ofComponents (reselect V W i) (fun f =>
    ObjectProperty.hom_ext _ (Grid.map_ext
      ((Category.comp_id f.hom.app).trans (Category.id_comp f.hom.app).symm)))

/-- The explicit inverse can be used to add a direction without reindexing
the category of the simultaneous data. -/
theorem reassemble_equiv : (reassemble V W i).IsEquivalence := by
  letI := select_equiv V W i
  letI := Functor.isEquivalence_of_iso (reselectIso V W i).symm
  exact Functor.isEquivalence_of_comp_right (reassemble V W i) (select V W i)

end SHIGURE.Transition.Residual
