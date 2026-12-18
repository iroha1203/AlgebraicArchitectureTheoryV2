import Mathlib.CategoryTheory.Endomorphism

/-! # Transport and defect around a triangle in Proposition 12.18

## Implementation notes

Aut uses function composition for multiplication. Thus g followed
by f is written g ≫ f on arrows, while the corresponding product
of automorphisms has f on the left. Keeping the objects distinct
lets us check the conjugation formula without identifying all fibers
with a single group.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory
variable {C : Type u} [Groupoid.{v} C] {P Q R S : C}

/-- Conjugation by the transition from Q to P. -/
def transport (f : Q ⟶ P) : Aut Q ≃* Aut P :=
  Aut.autMulEquivOfIso (asIso f)

/-- The underlying arrow of conjugation. -/
theorem transport_hom (f : Q ⟶ P) (a : Aut Q) :
    (transport f a).hom = inv f ≫ a.hom ≫ f := rfl

/-- The loop starting at P, via R and Q, in the composition order
of Proposition 12.18. -/
def defect (f : Q ⟶ P) (g : R ⟶ Q) (h : R ⟶ P) : Aut P :=
  asIso (inv h ≫ g ≫ f)

/-- The loop as an actual arrow in the groupoid. -/
theorem defect_hom (f : Q ⟶ P) (g : R ⟶ Q) (h : R ⟶ P) :
    (defect f g h).hom = inv h ≫ g ≫ f := rfl

/-- The loop is trivial precisely when the triangle commutes. -/
theorem defect_one (f : Q ⟶ P) (g : R ⟶ Q) (h : R ⟶ P) :
    defect f g h = 1 ↔ g ≫ f = h := by
  constructor
  · intro e
    have q : inv h ≫ g ≫ f = 𝟙 P := congrArg Iso.hom e
    simpa only [IsIso.hom_inv_id_assoc,Category.comp_id] using congrArg (h ≫ ·) q
  · intro e
    apply Aut.ext
    rw [defect_hom,e,IsIso.inv_hom_id]
    rfl

end SHIGURE.Banded.Loop
