import Formal.SHIGURE.Part6.RepairObservation.Linear.Evidence
import Formal.SHIGURE.Part6.RepairObservation.Network.Solutions

/-! # Dual certificates for actual repairs

Theorem 21.3 applied to Construction 21.1. A certificate acts on the
original relative face space and tests the signed defect of the actual
input. Its vanishing on allowable corrections uses the same scope as the
repair groupoid.

## Implementation notes

All three components come from the common projection kernels of
Chapter 11. The comparison with repairs uses the object bijection from
Proposition 21.2, so existence here includes the actual primitive lifts.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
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
  (S : Set L.Candidate) (v : P)

open Freeze Space

/-- The instance of Theorem 21.3 supplied by (21.1). -/
def correctionProblem :
    Correction k P (edges L (R := F.op 0) k S) (G2 k L.P (F.op 0)) where
  D := edgeD L k lin S
  B := F.inputMap L k C fixed aff
  b := F.baseTerm L k (fixed 0)

local notation "A" => F.correctionProblem L k lin C fixed aff S

/-- The class is the image of the negative relative defect. -/
theorem obstruction_eq :
    (A).obstruction v = F.projection L k lin S (F.rhs L k C fixed aff v) := rfl

/-- The kernel on input displacements is computed in the original
relative face and edge spaces. -/
theorem direction_zero_iff (n : P) :
    (A).direction n = 0 ↔
      ∃ h : edges L (R := F.op 0) k S, (F.op 0).d1 K h.val = -(C n) := by
  rw [Correction.direction_eq_zero]
  exact exists_congr fun h => Subtype.ext_iff

include same in
/-- Solvability refers to the actual groupoid at this input. -/
theorem repair_iff :
    Nonempty (Repair (F.frame v) L S) ↔ (A).Solvable v :=
  (F.projection_eq_zero_iff L k lin same C fixed aff S v).symm.trans
    ((A).solvable_iff v).symm

include same in
/-- At a repairable input the class of any displacement is independent
of the chosen repair, even before dividing by reidentifications. -/
theorem repair_displacement (x : Repair (F.frame v) L S) (n : P) :
    F.projection L k lin S (F.rhs L k C fixed aff (v + n)) = (A).direction n :=
  (A).obstruction_at ((F.repair_iff L k lin same C fixed aff S v).mp ⟨x⟩) n

include same in
/-- Impossibility is detected by a functional that kills the original
path-difference operator, with no finite dimensionality hypothesis. -/
theorem no_repair_iff :
    ¬ Nonempty (Repair (F.frame v) L S) ↔
      ∃ ψ : Module.Dual k (G2 k L.P (F.op 0)),
        ψ.comp (edgeD L k lin S) = 0 ∧ ψ (F.rhs L k C fixed aff v) ≠ 0 :=
  (F.repair_iff L k lin same C fixed aff S v).not.trans ((A).impossible_iff v)

end SHIGURE.Ariadne.InputFamily
