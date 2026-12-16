import Formal.SHIGURE.Part4.Ariadne.PatchObjects

/-! # Gluing strictly agreeing actual repairs in Theorem 11.6

## Implementation notes

Apply the unique gluing of solutions, then transfer the entire
statement through the bijections of Theorems 11.5 and 11.6.
This avoids any choice of representative up to isomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.Patch
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- Agreement on every intersection uniquely determines an actual repair,
including its individual lifts. -/
theorem glue_repairs (L : Layout K) {J : Type o} (U : J → Closed K)
    (c : Closed.Covers U) (A : ∀ i, LocalRepair H L.P (U i))
    (h : ∀ i j, (A i).restrict ((U i).inter_left (U j)) =
      (A j).restrict ((U i).inter_right (U j))) :
    ∃! D : Repair H L Set.univ, ∀ i, LocalRepair.ofGlobal D (U i) = A i := by
  have he (i j : J) : (A i).solve.restrict ((U i).inter_left (U j)) =
      (A j).solve.restrict ((U i).inter_right (U j)) := by
    rw [← LocalRepair.solve_restrict, ← LocalRepair.solve_restrict, h i j]
  obtain ⟨d, hd, hu⟩ := existsUnique_ofGlobal_eq L U c (fun i => (A i).solve) he
  refine ⟨d.realize, fun i => ?_, fun D hD => ?_⟩
  · apply (localRepairEquiv H L.P (U i)).injective
    change (LocalRepair.ofGlobal d.realize (U i)).solve = (A i).solve
    rw [LocalRepair.solve_ofGlobal, Solution.solve_realize]
    exact hd i
  · apply (repairEquiv H L Set.univ).injective
    change D.solve = d.realize.solve
    rw [Solution.solve_realize]
    apply hu
    intro i
    rw [← LocalRepair.solve_ofGlobal, hD i]

end SHIGURE.Ariadne.Patch
