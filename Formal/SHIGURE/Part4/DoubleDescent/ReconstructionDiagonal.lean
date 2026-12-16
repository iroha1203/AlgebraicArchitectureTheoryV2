import Formal.SHIGURE.Part4.DoubleDescent.InterchangeUnitExample
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionOrders

/-! # The two orders for diagonal restrictions in Example 10.5

## Implementation notes

Take the two diagonal tests of the shared sort on the common restriction.
The comparison on each axis inserts the identity transition. A transition
away from the diagonal is not required to be the identity in the general
construction.
-/

noncomputable section
namespace SHIGURE.Transition.Grid.UnitExample
open CategoryTheory AlgebraicGeometry Copying
variable (S : Scheme.{0})

/-- Insert the required diagonal transition on each sheaf. -/
def insert : ZariskiSheaf S ⥤ (unit S).FullSubcategory where
  obj A := ⟨⟨A, Iso.refl _⟩, rfl⟩
  map f := ObjectProperty.homMk ⟨f, by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ f
    simp⟩

/-- The unit condition eliminates the extra choice of a transition. -/
theorem insert_equiv : (insert S).IsEquivalence where
  faithful := ⟨fun {A B} _ _ h =>
    congrArg (fun f : (insert S).obj A ⟶ (insert S).obj B => f.hom.app) h⟩
  full := ⟨fun {_ _} f => ⟨f.hom.app, rfl⟩⟩
  essSurj := ⟨fun A => by
    refine ⟨A.obj.obj, ⟨ObjectProperty.isoMk _ (isoMk (Iso.refl _) ?_)⟩⟩
    change 𝟙 _ ≫ A.obj.iso.hom = 𝟙 _ ≫ 𝟙 _
    exact congrArg (𝟙 A.obj.obj ≫ ·) A.property⟩

/-- At either projection the two orders of inserting diagonal identities agree. -/
def face : insert S ⋙ ((unit S).ι ⋙ (diagonal S).left.apply) ≅ insert S ⋙ (unit S).ι :=
  NatIso.ofComponents (fun A => isoMk (Iso.refl A) (by
    change 𝟙 A ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp)) (fun {A B} f => hom_ext ((Category.comp_id f).trans (Category.id_comp f).symm))

/-- The two unit tests on a transition agree before and after insertion. -/
def square : Change (𝟭 (ZariskiSheaf S)) (𝟭 _)
    ((unit S).ι ⋙ (diagonal S).left.apply) ((unit S).ι ⋙ (diagonal S).right.apply)
    (insert S) (insert S ⋙ (unit S).ι) :=
  ⟨face S, face S⟩

/-- Invariance of the unit test under conjugation. -/
theorem transport {A B : Data (𝟭 (ZariskiSheaf S)) (𝟭 _)} (e : A ≅ B)
    (h : unit S A) : unit S B := by
  have w : e.hom.app ≫ B.iso.hom = A.iso.hom ≫ e.hom.app := e.hom.comm
  change A.iso.hom = 𝟙 _ at h
  rw [h, Category.id_comp] at w
  apply (cancel_epi ((forget _ _).mapIso e).hom).mp
  exact w.trans (Category.comp_id e.hom.app).symm

/-- An actual pair of successive comparisons on the category of sheaves. -/
def stage : (diagonal S).Stage (unit S) (unit S)
    (ZariskiSheaf S) (ZariskiSheaf S) (ZariskiSheaf S) where
  p := 𝟭 _
  q := 𝟭 _
  test := unit S
  base := insert S
  chart := insert S
  overlap := insert S ⋙ (unit S).ι
  square := square S
  detect X := by
    change X.iso.hom = 𝟙 _ ↔ 𝟙 _ ≫ X.iso.hom ≫ 𝟙 _ = 𝟙 _
    simp
  transport := transport S
  baseEquiv := insert_equiv S
  chartEquiv := insert_equiv S
  overlapFull := by letI := insert_equiv S; infer_instance
  overlapFaithful := by letI := insert_equiv S; infer_instance

open MixedSquare.Example

/-- On either axis only the unit comparison is inserted. -/
def faces : Faces (stage S) (stage S) where
  iso := Iso.refl _
  horizontal X := by
    change 𝟙 X ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ 𝟙 _
    simp
  vertical X := by
    change 𝟙 X ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp

attribute [local instance] Stage.restrict_isEquivalence

/-- Both orders preserve even the nonidentity marking that exchanges the two labels. -/
theorem preserve_exchange :
    (faces S).xi.hom.app ((stage S).restrict.obj (two S)) ≫
      (((faces S).recover _).trivialization
        ((stage S).restrict.mapIso (MixedSquare.Example.swap S))).hom =
    (((stage S).recover _).trivialization
      ((stage S).restrict.mapIso (MixedSquare.Example.swap S))).hom :=
  (faces S).fixed _

/-- Holding the target marking fixed excludes the wrong comparison on a nonempty overlap. -/
theorem reject_exchange (x : S) :
    let B := (stage S).recover ((stage S).restrict.obj (two S))
    let C := (faces S).recover ((stage S).restrict.obj (two S))
    (B.xi C).hom ≫ (C.trivialization (Iso.refl _)).hom ≠
      (B.trivialization ((stage S).restrict.mapIso (MixedSquare.Example.swap S))).hom := by
  intro B C h
  have w := (B.descend_trivialization_iff C
    ((stage S).restrict.mapIso (MixedSquare.Example.swap S)) (Iso.refl _) (𝟙 _)).mp h
  rw [Category.id_comp] at w
  apply swap_ne _ x
  apply (stage S).restrict.map_injective
  rw [(stage S).restrict.map_id]
  exact w.symm

end SHIGURE.Transition.Grid.UnitExample
