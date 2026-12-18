import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionActual
import Formal.SHIGURE.Part4.Ariadne.RegionalData
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Arbitrary permission sets in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) {H : Frame K R} (L : Layout K) (S : Set L.Candidate)

/-- Test only forbidden candidates present in each individual stage. -/
def Permitted (H : Frame K R) :=
  {A : Repairs c L H // ∀ i, Regional.Allowed L S (A.val i)}

/-- Project the actual operations and test the original permission set. -/
def projectPermitted (A : Repair H L S) : Permitted c L S H := by
  let B := (repairInclusion L H (Set.subset_univ S)).obj A
  refine ⟨restrictRepair c L B,fun i d hd h => ?_⟩
  exact (read_repair c L B i ⟨d.val,hd⟩).2.trans (A.forbidden d h)

/-- The forbidden operations are recovered by testing each candidate
at one stage containing its edge. -/
theorem permitted_bijective (H : Frame K R) :
    Function.Bijective (projectPermitted c L S (H := H)) := by
  constructor
  · intro A B e
    have k := (repair c L H).injective (a₁ := (repairInclusion L H (Set.subset_univ S)).obj A)
      (a₂ := (repairInclusion L H (Set.subset_univ S)).obj B) (congrArg Subtype.val e)
    have op := congrArg Repair.op k
    exact Repair.ext op
  · rintro ⟨a,ha⟩
    obtain ⟨B,rfl,_⟩ := exists_repair c L a
    refine ⟨⟨B.lift,B.op,B.over,B.factor,B.face,B.fixed,?_⟩,rfl⟩
    intro d h
    obtain ⟨i,hd⟩ := c.edges d.val
    exact (read_repair c L B i ⟨d.val,hd⟩).2.symm.trans (ha i d hd h)

/-- The compatible permitted repairs recover precisely the solutions
of the original equation in the prescribed subgroup of degree one. -/
def solutions (H : Frame K R) : Permitted c L S H ≃ Solution H L S :=
  (Equiv.ofBijective _ (permitted_bijective c L S H)).symm.trans (repairEquiv H L S)

end SHIGURE.Exhaustion
