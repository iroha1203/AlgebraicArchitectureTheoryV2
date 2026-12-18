import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStages
import Formal.SHIGURE.Part4.Ariadne.PatchGluing

/-! # Strict towers of actual repairs in Construction 13.4

## Implementation notes

Use the original repairs as objects, retaining both the chosen lifts
and the operations. Passing to isomorphism classes before taking
the limit would discard the local arrows needed for gluing.
-/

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

/-- Restriction of all four sorts of cells is covered in the sense
of the primitive gluing theorem. -/
theorem Cover.covers : Closed.Covers c.part :=
  ⟨c.vertices,c.edges,c.faces,c.triples⟩

/-- The tower remembers the actual operations and their lifts.
Only adjacent equations are imposed. -/
def Repairs (H : Frame K R) :=
  {A : ∀ i, LocalRepair H L.P (c.part i) //
    ∀ i, (A (i+1)).restrict (c.inc (Nat.le_succ i)) = A i}

/-- Convert adjacent equations to agreement of the plans at
arbitrary pairs of comparable stages. -/
theorem plans (A : Repairs c L H) {a b : ℕ} (e : a ≤ b) :
    (A.val b).solve.restrict (c.inc e) = (A.val a).solve := by
  induction e with
  | refl => exact LocalSolution.restrict_refl _
  | @step j h ih =>
    rw [← LocalSolution.restrict_trans _ (c.inc h) (c.inc (Nat.le_succ j)),
      ← LocalRepair.solve_restrict,A.property j,ih]

/-- The two repairs agree strictly on each common piece. -/
theorem repair_inter (A : Repairs c L H) (a b : ℕ) :
    (A.val a).restrict ((c.part a).inter_left (c.part b)) =
      (A.val b).restrict ((c.part a).inter_right (c.part b)) := by
  apply (localRepairEquiv _ _ _).injective
  change (LocalRepair.solve _) = (LocalRepair.solve _)
  rw [LocalRepair.solve_restrict,LocalRepair.solve_restrict,
    ← plans c L A (le_max_left a b), ← plans c L A (le_max_right a b),
    LocalSolution.restrict_trans,LocalSolution.restrict_trans]

end SHIGURE.Exhaustion
