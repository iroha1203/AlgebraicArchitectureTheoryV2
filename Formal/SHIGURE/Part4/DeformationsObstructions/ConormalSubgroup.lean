import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalProjection

/-! # The additive quotient of sections before sheafification

## Implementation notes

The denominator is pulled back along the subtype of ideal sections.
For an arbitrary restriction-stable family this is an intersection,
since taking the local closure of the product may enlarge it beyond
the original ideal. Under Local, square_le identifies the denominator
with the entire locally generated square as in (12.6). Products on a
single domain need not exhaust that square, and representatives may
only exist on a cover. We therefore sheafify the presheaf of additive
quotients before identifying it with the kernel.
-/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ CommRingCat.{max u v})
  {X Y : Cᵒᵖ}
variable {O} (J : GrothendieckTopology C)
namespace Ideals
variable (A : Ideals O)

/-- In (12.6) the square is an additive subgroup of the ideal. -/
def sub (X : Cᵒᵖ) : AddSubgroup (A.atObj X) :=
  ((A.square J).atObj X).toAddSubgroup.comap (A.atObj X).toAddSubgroup.subtype

/-- This additive quotient is taken on a single domain. -/
abbrev Normal (X : Cᵒᵖ) := (A.atObj X) ⧸ A.sub J X

/-- Reduction of an ideal section to this quotient. -/
def modSquare (X : Cᵒᵖ) : A.atObj X →+ A.Normal J X :=
  QuotientAddGroup.mk' _

/-- Every element of the sectionwise quotient is represented. -/
theorem modSquare_onto (X : Cᵒᵖ) : Function.Surjective (A.modSquare J X) :=
  QuotientAddGroup.mk_surjective

/-- The reduction vanishes precisely on sections of the square. -/
theorem modSquare_zero (x : A.atObj X) :
    A.modSquare J X x = 0 ↔ x.val ∈ (A.square J).atObj X :=
  QuotientAddGroup.eq_zero_iff x

/-- Restrict a section of the original ideal. -/
def cutIdeal (f : X ⟶ Y) : A.atObj X →+ A.atObj Y :=
  ((O.map f).hom.toAddMonoidHom.comp (A.atObj X).toAddSubgroup.subtype).codRestrict _
    (fun x => A.stable f x.property)

/-- The restriction descends modulo the square. -/
def cutNormal (f : X ⟶ Y) : A.Normal J X →+ A.Normal J Y :=
  QuotientAddGroup.map _ _ (A.cutIdeal f) (fun _ h => (A.square J).stable f h)

/-- Evaluation on representatives. -/
theorem cutNormal_apply (f : X ⟶ Y) (x : A.atObj X) :
    A.cutNormal J f (A.modSquare J X x) =
      A.modSquare J Y (A.cutIdeal f x) := rfl

end Ideals

end SHIGURE.Conormal
