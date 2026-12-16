import Formal.SHIGURE.Part4.DoubleDescent.SelectAxisData

/-! # Recovering all local maps after selecting a direction in Theorem 10.6

## Implementation notes

Definition 10.4 uses a single local map for all transition squares.
We keep that map and recover its equations one index at a time.
Reading only the projections to mixed faces would lose the chosen
equation when the remaining family is empty.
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

/-- The first transition of `select` is the original identification in
the direction chosen for the induction in Theorem 10.6. -/
theorem select_obj_θ (X : (valid V W).FullSubcategory) :
    ((select V W i).obj X).obj.θ = Pi.isoApp X.obj.iso i := rfl

/-- The remaining identifications of Theorem 10.6 retain both maps of
the original isomorphism at each unselected index. -/
theorem select_obj_η (X : (valid V W).FullSubcategory) (j : Rest i) :
    Pi.isoApp ((select V W i).obj X).obj.η j = Pi.isoApp X.obj.iso j.val := rfl

/-- The map used for naturality in Theorem 10.6 is unchanged by `select`. -/
theorem select_map_app {X Y : (valid V W).FullSubcategory} (f : X ⟶ Y) :
    ((select V W i).map f).hom.app = f.hom.app := rfl

/-- Recover every morphism of Definition 10.4 from the chosen square
and the squares indexed by the remaining directions in Theorem 10.6. -/
def selectFullyFaithful : (select V W i).FullyFaithful where
  preimage f := by
    refine ObjectProperty.homMk ⟨f.hom.app, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      exact f.hom.hor
    · exact congrFun f.hom.ver (⟨j, hj⟩ : Rest i)
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The inverse on arrows of `select` uses the given local map,
including for noninvertible arrows in Theorem 10.6. -/
theorem select_preimage_app {X Y : (valid V W).FullSubcategory}
    (f : (select V W i).obj X ⟶ (select V W i).obj Y) :
    ((selectFullyFaithful V W i).preimage f).hom.app = f.hom.app := rfl

end SHIGURE.Transition.Residual
