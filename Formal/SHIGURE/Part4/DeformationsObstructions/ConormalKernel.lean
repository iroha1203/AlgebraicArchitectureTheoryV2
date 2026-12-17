import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalSheaf

/-! # The kernel on sections of a sheaf quotient -/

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

/-- A section maps to zero before sheafification exactly when it lies in the ideal. -/
theorem reduce_zero (x : O.obj X) : A.reduce.app X x = 0 ↔ x ∈ A.atObj X :=
  Ideal.Quotient.eq_zero_iff_mem

/-- Every ideal section is killed by projection, before assuming locality. -/
theorem project_of_mem {x : O.obj X} (hx : x ∈ A.atObj X) :
    (A.project J).app X x = 0 := by
  change (toSheafify J A.raw).app X (A.reduce.app X x) = 0
  rw [(A.reduce_zero x).mpr hx,map_zero]

/-- For the local ideal in (12.6), vanishing in the sheaf quotient is detected by
local vanishing in the raw quotient. -/
theorem project_zero (h : A.Local J) (x : O.obj X) :
    (A.project J).app X x = 0 ↔ x ∈ A.atObj X := by
  change (toSheafify J A.raw).app X (A.reduce.app X x) = 0 ↔ _
  constructor
  · intro e
    apply h x
    have a := Presheaf.equalizerSieve_mem J (toSheafify J A.raw)
      (A.reduce.app X x) 0 (e.trans (map_zero _).symm)
    apply J.superset_covering _ a
    intro Z f hf
    rw [locus_iff,← reduce_zero]
    change A.raw.map f.op (A.reduce.app X x) = A.raw.map f.op 0 at hf
    rw [NatTrans.naturality_apply]
    exact hf.trans (map_zero _)
  · intro e
    rw [(A.reduce_zero x).mpr e,map_zero]

/-- Two ambient representatives have equal images precisely when their
difference belongs to the ideal on that very domain. -/
theorem project_eq (h : A.Local J) (x y : O.obj X) :
    (A.project J).app X x = (A.project J).app X y ↔ x - y ∈ A.atObj X := by
  rw [← project_zero J A h,map_sub,sub_eq_zero]

end Ideals

end SHIGURE.Conormal
