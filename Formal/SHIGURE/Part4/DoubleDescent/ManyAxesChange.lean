import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesAssemble
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesResidual

/-! # Restricting a family of residual transitions in Theorem 10.6

## Implementation notes

The chart comparison is common to all remaining directions. On the
overlap for direction i use only the comparison for that overlap.
The simultaneous change is determined by these individual changes
even when they insert nontrivial exchange maps.
-/

noncomputable section
namespace SHIGURE.Transition.Face
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C] {D : Type a} [Category.{b} D]
  {p q : C ⥤ D} {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {H : I → Type e} [∀ i, Category.{f} (H i)] {r s : ∀ i, C ⥤ E i}
  (B : ∀ i, Face p q (r i) (s i) (H i))
  {A : Type g} [Category.{h} A] {J : I → Type l} [∀ i, Category.{m} (J i)]
  {P : ObjectProperty (Data p q)} (F : A ⥤ P.FullSubcategory)
  (G : ∀ i, J i ⥤ Data (B i).p' (B i).q')
  {t z : ∀ i, A ⥤ J i}
  (L : ∀ i, Change (t i) (z i) (P.ι ⋙ (B i).left.apply) (P.ι ⋙ (B i).right.apply) F (G i))

/-- Restrict all residual transitions, imposing their mixed squares simultaneously. -/
def simultaneous :
    Change (Functor.pi' t) (Functor.pi' z) (P.ι ⋙ (combine B).left.apply)
      (P.ι ⋙ (combine B).right.apply) F
      (Family.overlap (fun i => (B i).p') (fun i => (B i).q') G) :=
  ⟨Family.assemble _ _ (fun i => (L i).src), Family.assemble _ _ (fun i => (L i).tgt)⟩

/-- The restriction of each remaining transition uses precisely its own square. -/
theorem read_component (X : Residual.Raw t z) (i : I) :
    (Residual.component r s i).obj
      ((combine B).read P ((simultaneous B F G L).move X)) =
    (B i).grid.read P ((L i).move ((Residual.component t z i).obj X)) := rfl

end SHIGURE.Transition.Face
