import Formal.SHIGURE.Part4.Ariadne.StrictPairArrow

/-! # Changing the internal leg of a strict pullback in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.StrictPair
open CategoryTheory Limits
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} {γ : J ⥤ B}
  {P : Set I} {P' : Set I'} {Q : Set J}

variable (F : I ⥤ I') (hF : F ⋙ β' = β) (pF : ∀ x ∈ P, F.obj x ∈ P')
  (γ : J ⥤ B) (Q : Set J)

/-- The strict equality of projections transports the given equality
of shared objects. The external object and its permission stay fixed. -/
def changeLeft (hF : F ⋙ β' = β) (pF : ∀ x ∈ P, F.obj x ∈ P') (γ : J ⥤ B) (Q : Set J)
    (x : Pair β γ P Q) : Pair β' γ P' Q :=
  ⟨F.obj x.left, x.right, pF x.left x.internal, x.external,
    (Functor.congr_obj hF x.left).trans x.same⟩

/-- Equality on shared arrows follows from equality of functors
together with the original square. -/
theorem change_square {x y : Pair β γ P Q} (f : x ⟶ y) :
    β'.map (F.map (left f)) ≫ eqToHom (changeLeft F hF pF γ Q y).same =
      eqToHom (changeLeft F hF pF γ Q x).same ≫ γ.map (right (x := x) (y := y) f) := by
  have m := Functor.congr_hom hF (left f)
  dsimp only [Functor.comp_map, Functor.comp_obj] at m
  rw [m]
  simp only [Category.assoc, eqToHom_trans, square f, eqToHom_trans_assoc]

/-- Theorem 11.9. Apply a functor preserving both the shared
projection and membership of the chosen full subcategories. -/
def map (hF : F ⋙ β' = β) (pF : ∀ x ∈ P, F.obj x ∈ P') (γ : J ⥤ B) (Q : Set J) :
    Pair β γ P Q ⥤ Pair β' γ P' Q where
  obj := changeLeft F hF pF γ Q
  map {x y} f := arrow (F.map (left f)) (right (x := x) (y := y) f) (change_square F hF pF γ Q f)
  map_id x := ext (F.map_id x.left) rfl
  map_comp f g := ext (F.map_comp (left f) (left g)) rfl

end SHIGURE.Ariadne.StrictPair
