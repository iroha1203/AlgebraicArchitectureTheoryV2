import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeMixed
import Formal.SHIGURE.Part4.DoubleDescent.ExchangeCubeRead
import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesChange

/-! # Applying the three-direction comparison to all residual pairs

## Implementation notes

Read the two actual overlap arrows of the simultaneous restriction.
Specifying the top and side as these exchanges ties the two mixed
squares to the same single-direction descent. The bottom and back
are the exchanges on the common refinements.
-/

noncomputable section
namespace SHIGURE.Transition.Face
open CategoryTheory
universe w u v a b c d e f g h l m o n y x
variable {C : Type u} [Category.{v} C] {D : Type a} [Category.{b} D]
  {p q : C ⥤ D} {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {H : I → Type e} [∀ i, Category.{f} (H i)] {r s : ∀ i, C ⥤ E i}
  (B : ∀ i, Face p q (r i) (s i) (H i))
  {A : Type g} [Category.{h} A] {J : I → Type l} [∀ i, Category.{m} (J i)]
  {P : ObjectProperty (Data p q)} (F : A ⥤ P.FullSubcategory)
  (G : ∀ i, J i ⥤ Data (B i).p' (B i).q')
  {t z : ∀ i, A ⥤ J i}
  (L : ∀ i, Change (t i) (z i) (P.ι ⋙ (B i).left.apply) (P.ι ⋙ (B i).right.apply) F (G i))

variable {M : Type o} [Category.{n} M] {N : Type y} [Category.{x} N]
  {i j : I} (K : Face (t i) (z i) (t j) (z j) M) (U : Face (r i) (s i) (r j) (s j) N)
  {R : M ⥤ N} [R.Faithful]

/-- Read the two component arrows of the simultaneous restriction in (10.1). -/
theorem read_mixed
    (W : Cube K.grid U.grid (F ⋙ P.ι ⋙ forget p q)
      (G i ⋙ forget _ _) (G j ⋙ forget _ _) R)
    (a : W.top = (B i).grid.underlyingChange (L i))
    (b : W.side = (B j).grid.underlyingChange (L j))
    (X : Residual.Raw t z) :
    K.grid.Mixed (Pi.isoApp X.iso i) (Pi.isoApp X.iso j) ↔
      let Y := (combine B).read P ((simultaneous B F G L).move X)
      U.grid.Mixed (Pi.isoApp Y.iso i) (Pi.isoApp Y.iso j) := by
  have h := W.mixed_iff (X := X.obj) (Pi.isoApp X.iso i) (Pi.isoApp X.iso j)
  rw [a, b] at h
  exact h

end SHIGURE.Transition.Face
