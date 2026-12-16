import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesChange
import Formal.SHIGURE.Part4.DoubleDescent.TransitionEquivalence

/-! # Descending all residual transitions before the residual equations

## Implementation notes

An arbitrary family of isomorphisms on the remaining overlaps need
not descend. The mixed equations precisely promote it to one arrow of
the chosen descent problem on each overlap. We recover these arrows
before any test of the remaining cocycles or their mutual mixed squares.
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

/-- One-direction descent recovers all the remaining transitions and
compatible local maps without a choice of lifts for overlap objects. -/
theorem simultaneous_isEquivalence (h : F.IsEquivalence)
    (k : ∀ i, (G i).Full ∧ (G i).Faithful) :
    (simultaneous B F G L).apply.IsEquivalence := by
  obtain ⟨full, faithful⟩ := Family.overlap_fullyFaithful _ _ G k
  exact (simultaneous B F G L).isEquivalence

/-- On maps, every face uses the same restriction of the same local map. -/
theorem simultaneous_map {X Y : Residual.Raw t z} (k : X ⟶ Y) :
    ((simultaneous B F G L).apply.map k).app = F.map k.app := rfl

end SHIGURE.Transition.Face
