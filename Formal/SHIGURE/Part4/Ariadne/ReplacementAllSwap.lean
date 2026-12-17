import Formal.SHIGURE.Part4.Ariadne.StrictPairEquivalence

/-! # Interchanging the two strict factors in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory StrictPair
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {J : Type w} [Groupoid.{t} J]
  {B : Type a} [Groupoid.{b} B] {D : Type c} [Groupoid.{d} D]
  (β : I ⥤ B) (γ : J ⥤ B) (P : Set I) (Q : Set J)

/-- An equality on the overlap can be read in the other direction. -/
def reverse (x : Pair β γ P Q) : Pair γ β Q P :=
  ⟨x.right,x.left,x.external,x.internal,x.same.symm⟩

/-- Transport the strict arrow equation to the reversed order. -/
theorem reversed {x y : Pair β γ P Q} (f : x ⟶ y) :
    γ.map (right f) ≫ eqToHom (reverse β γ P Q y).same =
      eqToHom (reverse β γ P Q x).same ≫ β.map (left f) := by
  have h := congrArg (fun g => eqToHom x.same.symm ≫ g ≫ eqToHom y.same.symm) (square f)
  simpa only [Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,
    eqToHom_trans_assoc,Category.id_comp] using h.symm

/-- Interchange the two factors on objects and arrows. -/
def swap : Pair β γ P Q ⥤ Pair γ β Q P where
  obj := reverse β γ P Q
  map f := StrictPair.arrow (right f) (left f) (reversed β γ P Q f)
  map_id _ := StrictPair.ext rfl rfl
  map_comp _ _ := StrictPair.ext rfl rfl

/-- Swapping twice preserves every comparison. -/
theorem twice : swap β γ P Q ⋙ swap γ β Q P = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact StrictPair.ext rfl rfl

/-- Use either side of the pair for an identification of presentations. -/
def interchange : Pair β γ P Q ≌ Pair γ β Q P :=
  CategoryTheory.Equivalence.mk (swap β γ P Q) (swap γ β Q P)
    (eqToIso (twice β γ P Q).symm) (eqToIso (twice γ β Q P))

end SHIGURE.Ariadne.Replacement
