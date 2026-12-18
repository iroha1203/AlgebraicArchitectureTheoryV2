import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalRaw

/-! # Maps out of the sectionwise quotient in Section 12.7 -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{t})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)

variable {D : Cᵒᵖ ⥤ CommRingCat.{t}} (g : O ⟶ D)
  (e : ∀ X (x : O.obj X), x ∈ A.atObj X → g.app X x = 0)

/-- A map killing the ideal descends to each quotient ring. -/
def descend (h : ∀ X (x : O.obj X), x ∈ A.atObj X → g.app X x = 0)
    (X : Cᵒᵖ) : A.raw.obj X ⟶ D.obj X :=
  CommRingCat.ofHom (Ideal.Quotient.lift (A.atObj X) (g.app X).hom (h X))

/-- Evaluation at any represented section recovers the given morphism. -/
theorem descend_apply (x : O.obj X) :
    A.descend g e X (A.reduce.app X x) = g.app X x := rfl

/-- These local descents commute with all restrictions. -/
def factor (h : ∀ X (x : O.obj X), x ∈ A.atObj X → g.app X x = 0) :
    A.raw ⟶ D where
  app X := A.descend g h X
  naturality X Y f := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := A.reduce_onto X z
    change A.descend g h Y (A.raw.map f (A.reduce.app X x)) =
      D.map f (A.descend g h X (A.reduce.app X x))
    rw [← NatTrans.naturality_apply,descend_apply,descend_apply,NatTrans.naturality_apply]

/-- The factorization holds as an equality of natural transformations. -/
theorem reduce_factor : A.reduce ≫ A.factor g e = g := by
  ext X x
  exact A.descend_apply g e x

end Ideals

end SHIGURE.Conormal
