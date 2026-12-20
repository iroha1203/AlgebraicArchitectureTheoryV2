import Formal.SHIGURE.Part6.RepairObservation.Restore.Action
import Formal.SHIGURE.Part6.RepairObservation.Restore.Values

/-! # Restoring the actual lifts and operations of Proposition 21.9

## Implementation notes

The forward computation needs the decoded vector and the actual
selection. Its data fields use multiplication in the original projection
kernel and composition in the original category. The matrix equation
and the comparison of Proposition 21.2 occur only in erased proofs.
There is no search for a repair and no evaluation of the input used as
a representative by the equation solver.
-/

namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver Freeze Space
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) {l d g : ℕ}
  (a : P ≃ₗ[k] (Fin l → k))
  (b : (edges L (R := F.op 0) k S) ≃ₗ[k] (Fin d → k))
  (c : (G2 k L.P (F.op 0)) ≃ₗ[k] (Fin g → k))

local notation "A" => F.correctionProblem L k lin C fixed aff S
local notation "M" => Correction.inCoordinates (A) a b c

/-- Proposition 21.9(4). The forward algorithm uses the actual reference
at the given input and the evaluated correction returned by elimination. -/
def repairOfCoordinates (v : P) (x : {x // (M).D x = (M).rhs (a v)}) :
    Repair (F.frame v) L S :=
  Solution.realize ⟨⟨(b.symm x.val).val, (b.symm x.val).property⟩,
    (F.equation_iff L k lin same C fixed aff S v (b.symm x.val)).mp
      (((A).equation_inCoordinates_iff a b c v x.val).mp x.property)⟩

local notation "restore" => F.repairOfCoordinates L k lin same C fixed aff S a b c

variable (v : P)

/-- The reference lift is multiplied on the left by this edge's
projection-kernel element. -/
theorem repairOfCoordinates_lift (x) (e : Edge V) :
    (restore v x).lift e =
      (F.op v).iota ((b.symm x.val).val e) * (F.op v).lift e := rfl

/-- The actual operation is the prescribed postcomposition at every edge. -/
theorem repairOfCoordinates_op (x) (e : Edge V) :
    (restore v x).op e =
      (F.op v).base e ≫ arrow ((F.op v).iota ((b.symm x.val).val e)) := rfl

/-- The computed object is the one prescribed by Proposition 21.2. -/
theorem repairOfCoordinates_eq (x) :
    restore v x = F.coordinateRepairs L k lin same C fixed aff S a b c v x := rfl

/-- The actual ratio of lifts recovers the entire numerical answer. -/
theorem repairOfCoordinates_coord (x) :
    (restore v x).coord = (b.symm x.val).val :=
  ((restore v x).coord_unique _ rfl).symm

/-- A common answer for indistinguishable inputs gives equal operations
exactly when the original reference operations agree. -/
theorem repairOfCoordinates_op_eq_iff (x : {x // (M).D x = (M).rhs (a v)})
    (w : P) (hw : (M).D x.val = (M).rhs (a w)) :
    (restore v x).op = (restore w ⟨x.val, hw⟩).op ↔ (F.op v).base = (F.op w).base :=
  (F.op 0).applyCoordinates_eq_iff L k S b x.val (F.op v).base (F.op w).base

end SHIGURE.Ariadne.InputFamily
