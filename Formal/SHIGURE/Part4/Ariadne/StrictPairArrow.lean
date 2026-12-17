import Formal.SHIGURE.Part4.Ariadne.StrictPairData

/-! # Strict arrows and their components in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.StrictPair
open CategoryTheory Limits
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} {γ : J ⥤ B}
  {P : Set I} {P' : Set I'} {Q : Set J}

/-- Pair any two arrows with equal images over the shared objects. -/
def arrow {x y : Pair β γ P Q} (f : x.left ⟶ y.left) (g : x.right ⟶ y.right)
    (h : β.map f ≫ eqToHom y.same = eqToHom x.same ≫ γ.map g) : x ⟶ y :=
  InducedCategory.homMk (X := x) (Y := y) (F := view) ⟨f, g, h⟩

/-- A strict arrow has no further data beyond its two components. -/
@[ext] theorem ext {x y : Pair β γ P Q} {f g : x ⟶ y}
    (h : left f = left g) (k : right f = right g) : f = g :=
  InducedCategory.hom_ext (F := view) (X := x) (Y := y) (CategoricalPullback.hom_ext h k)

end SHIGURE.Ariadne.StrictPair
