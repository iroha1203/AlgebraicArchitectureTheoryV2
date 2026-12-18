import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionRepairs

/-! # Gluing actual repairs over countably many pieces in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) {H : Frame K R} (L : Layout K)

/-- A global repair determines one strictly compatible sequence. -/
def restrictRepair (D : Repair H L Set.univ) : Repairs c L H := by
  refine ⟨fun i => LocalRepair.ofGlobal D (c.part i),?_⟩
  intro i
  apply (localRepairEquiv _ _ _).injective
  change (LocalRepair.solve _) = (LocalRepair.solve _)
  rw [LocalRepair.solve_restrict,LocalRepair.solve_ofGlobal,LocalRepair.solve_ofGlobal,
    LocalSolution.restrict_ofGlobal]

/-- In particular the coordinates retain each lift and operation. -/
theorem read_repair (D : Repair H L Set.univ) (i : ℕ) (e : (c.part i).edges) :
    ((restrictRepair c L D).val i).lift e.val = D.lift e.val ∧
    ((restrictRepair c L D).val i).op e.val = D.op e.val :=
  ⟨LocalRepair.ofGlobal_lift D _ e,LocalRepair.ofGlobal_op D _ e⟩

/-- An arbitrary collection of actual repairs satisfying the adjacent
equations comes from a unique global one. -/
theorem exists_repair (A : Repairs c L H) :
    ∃! D : Repair H L Set.univ, restrictRepair c L D = A := by
  obtain ⟨D,e,u⟩ := Patch.glue_repairs L c.part c.covers A.val (repair_inter c L A)
  exact ⟨D,Subtype.ext (funext e),fun D' h =>
    u D' (fun i => congrFun (congrArg Subtype.val h) i)⟩

/-- The comparison is a bijection on the original operations and lifts,
not just on the coordinates used to solve the linear equations. -/
def repair (H : Frame K R) : Repair H L Set.univ ≃ Repairs c L H :=
  Equiv.ofBijective (restrictRepair c L)
    ⟨fun _ _ h => (exists_repair c L _).unique h rfl,
      fun A => (exists_repair c L A).exists⟩

end SHIGURE.Exhaustion
