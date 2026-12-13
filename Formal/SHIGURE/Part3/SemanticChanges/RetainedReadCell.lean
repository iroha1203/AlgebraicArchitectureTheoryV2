import Formal.SHIGURE.Part3.SemanticChanges.RetainedFamilyDiagram

/-! # Scalar comparisons recovered from the two actual retained routes

## Implementation notes

In Theorem 7.7 we need the second square at the image of a chain.
The retained source and the native image are related by a functor
equality. Transport the comparison along this equality in readAt.
Using equality of the iterated and direct fixed data would lose the
original coefficient compositor.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.RetainedFamilyDiagram

open CategoryTheory SHIGURE.ConstrainedChanges

variable {I A B C D : Type*} [Category* I]
  [Category* A] [Category* B] [Category* C] [Category* D]
  {F : Pseudofunctor (LocallyDiscrete I) Cat}
  {G : Pseudofunctor (LocallyDiscrete I) Cat}
  {e : FamilyComparison F G} {a b : I} {k : a ⟶ b}
  {l : A ⥤ B} {m : B ⥤ D} {f : A ⥤ C} {g : C ⥤ D} {χ : l ⋙ m ≅ f ⋙ g}

local notation "comparison" n:max => changeNerveFamilyComparison e n

/-- Read the inverse retained comparison, including the two changes of
presentation. This uses the orientation of the coefficient family. -/
def readCell (d : RetainedFamilyDiagram e k l m f g χ) (n : ℕ) :
    changeNerveMap d.source n ⋙
        ((changeNerveFamily F n).map k.toLoc).toFunctor ⋙ (comparison n).app b ≅
      changeNerveMap d.source n ⋙
        (comparison n).app a ⋙ ((changeNerveFamily G n).map k.toLoc).toFunctor :=
  ((changeNerveMapIso (eqToIso
      (retainedReadPair l m d.source d.restricted d.target _ _ d.left d.bottom)) n).symm ≪≫
    (Functor.isoWhiskerRight (retainedNerveSquare l m f g χ n) (changeNerveMap d.target n) ≪≫
      changeNerveMapIso (eqToIso
        (retainedReadPair f g d.source d.changed d.target _ _ d.top d.right)) n)).symm

/-- The inverse comparison is the actual native cell after evaluation. -/
theorem readCell_eq (d : RetainedFamilyDiagram e k l m f g χ) (n : ℕ) :
    d.readCell n = Functor.isoWhiskerLeft (changeNerveMap d.source n)
      ((comparison n).naturality k) := by
  have h := d.readback n
  unfold Reads at h
  unfold readCell
  rw [h]
  simp
  rfl

/-- Theorem 7.6. Read the second stage at the image of the first.
Only the retained source changes, never the coefficient comparison. -/
def readAt (d : RetainedFamilyDiagram e k l m f g χ) {n : ℕ}
    (X : ChangeNerveGroupoid A n) (Y : (changeNerveFamily F n).obj ⟨a⟩)
    (h : (changeNerveMap d.source n).obj X = Y) :
    ((comparison n).app b).obj (((changeNerveFamily F n).map k.toLoc).toFunctor.obj Y) ⟶
      ((changeNerveFamily G n).map k.toLoc).toFunctor.obj (((comparison n).app a).obj Y) := by
  subst Y
  exact (d.readCell n).hom.app X

/-- This includes every vertex of the transported chain. -/
theorem readAt_eq (d : RetainedFamilyDiagram e k l m f g χ) {n : ℕ}
    (X : ChangeNerveGroupoid A n) (Y : (changeNerveFamily F n).obj ⟨a⟩)
    (h : (changeNerveMap d.source n).obj X = Y) :
    d.readAt X Y h = ((comparison n).naturality k).hom.app Y := by
  subst Y
  unfold readAt
  rw [readCell_eq]
  rfl

end SHIGURE.SemanticChanges.RetainedFamilyDiagram
