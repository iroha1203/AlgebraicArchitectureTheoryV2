import Formal.SHIGURE.Part6.RepairObservation.Effective.FiniteEvidence
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native

/-! # Left kernel computation for the scoped repair groupoid

Section 21.2 applied to the actual equations of Construction 21.1.

## Implementation notes

The two coordinates are for the allowed edge differences and the relative
face space. The computed functional therefore annihilates the actual
scoped coboundary, including the frozen coordinates. The comparison with
objects of the repair groupoid uses Proposition 21.2.
-/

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

variable {d t : ℕ} (b : edges L (R := F.op 0) k S ≃ₗ[k] (Fin d → k))
  (c : G2 k L.P (F.op 0) ≃ₗ[k] (Fin t → k)) (zero : ∀ x : k, Decidable (x = 0))

local notation "A" => F.correctionProblem L k lin C fixed aff S

include same in
/-- A repair exists precisely when the row scan finds no inconsistency. -/
theorem repair_iff_computed :
    Nonempty (Repair (F.frame v) L S) ↔ (A).computedDual b c zero v = none :=
  (F.repair_iff L k lin same C fixed aff S v).trans
    ((A).computedDual_none_iff b c zero v).symm

include same in
/-- On failure the computed row detects the actual signed relative defect. -/
theorem no_repair_iff_computed :
    ¬ Nonempty (Repair (F.frame v) L S) ↔
      ∃ ψ, (A).computedDual b c zero v = some ψ ∧
        ψ.comp (edgeD L k lin S) = 0 ∧ ψ (F.rhs L k C fixed aff v) ≠ 0 :=
  (F.repair_iff L k lin same C fixed aff S v).not.trans
    ((A).impossible_iff_computed b c zero v)

end SHIGURE.Ariadne.InputFamily
