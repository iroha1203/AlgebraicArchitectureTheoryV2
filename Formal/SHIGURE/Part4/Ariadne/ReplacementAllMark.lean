import Formal.SHIGURE.Part4.Ariadne.StrictPairArrow

/-! # Keeping the entire shared declaration in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory StrictPair
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {J : Type w} [Groupoid.{t} J]
  {B : Type a} [Groupoid.{b} B] {D : Type c} [Groupoid.{d} D]
  (β : I ⥤ B) (γ : J ⥤ B) (P : Set I) (Q : Set J)

variable (M : B ⥤ D)

/-- Read the common object through a fixed shared declaration. -/
def marked (x : Pair β γ P Q) : Pair (β ⋙ M) (γ ⋙ M) P Q :=
  ⟨x.left,x.right,x.internal,x.external,congrArg M.obj x.same⟩

/-- The same two arrows match after reading the declaration. -/
theorem marked_square {x y : Pair β γ P Q} (f : x ⟶ y) :
    (β ⋙ M).map (left f) ≫ eqToHom (marked β γ P Q M y).same =
      eqToHom (marked β γ P Q M x).same ≫ (γ ⋙ M).map (right (x := x) (y := y) f) := by
  have h := congrArg M.map (StrictPair.square f)
  rw [M.map_comp,M.map_comp,eqToHom_map,eqToHom_map] at h
  exact h

/-- Recode a strict pair without changing either side. -/
def mark : Pair β γ P Q ⥤ Pair (β ⋙ M) (γ ⋙ M) P Q where
  obj := marked β γ P Q M
  map {x y} f := StrictPair.arrow (left (x := x) (y := y) f) (right (x := x) (y := y) f) (marked_square β γ P Q M f)
  map_id _ := StrictPair.ext rfl rfl
  map_comp _ _ := StrictPair.ext rfl rfl

/-- No new objects match when the reading distinguishes shared objects. -/
theorem mark_objects (h : Function.Injective M.obj) :
    Function.Bijective (mark β γ P Q M).obj := by
  constructor
  · intro x y e
    have a := congrArg Pair.left e
    change x.left = y.left at a
    have b := congrArg Pair.right e
    change x.right = y.right at b
    cases x
    cases y
    cases a
    cases b
    rfl
  · intro x
    exact ⟨⟨x.left,x.right,x.internal,x.external,h x.same⟩,rfl⟩

/-- Faithful readings detect the full equality of reidentifications. -/
theorem mark_arrows [M.Faithful] (x y : Pair β γ P Q) :
    Function.Bijective ((mark β γ P Q M).map (X := x) (Y := y)) := by
  constructor
  · intro f g e
    have a := congrArg left e
    have b := congrArg right e
    exact StrictPair.ext a b
  · intro f
    let l := left f
    let r := right f
    have h : β.map l ≫ eqToHom y.same = eqToHom x.same ≫ γ.map r := by
      apply M.map_injective
      rw [M.map_comp,M.map_comp,eqToHom_map,eqToHom_map]
      exact StrictPair.square f
    exact ⟨StrictPair.arrow _ _ h,StrictPair.ext rfl rfl⟩

end SHIGURE.Ariadne.Replacement
