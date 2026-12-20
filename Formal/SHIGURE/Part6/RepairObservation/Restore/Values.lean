import Formal.SHIGURE.Part6.RepairObservation.Linear.Native
import Formal.SHIGURE.Part6.RepairObservation.Restore.Equation

/-! # Finite correction vectors and actual repairs

Proposition 21.9(4), in the original tower of Construction 21.1.

## Implementation notes

Pass through the object comparison of Proposition 21.2. Its inverse
recovers the original correction by ratios of lifts and need not be
used by the algorithm. In particular a matrix solution determines the
actual repair including its lifts, even if there are many solutions in
one isomorphism class.
-/

noncomputable section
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

variable (v : P)

/-- Decoding the entire solution fiber gives exactly the original objects
of the action groupoid in Proposition 21.2. -/
def coordinatePoints :
    {x // (M).D x = (M).rhs (a v)} ≃ F.Solutions L k lin C fixed aff S v :=
  ((A).coordinateSolutions a b c v).trans (EquationAction.points _ _ _ _)

/-- Coordinates in the action groupoid recover the supplied solution. -/
theorem coordinatePoints_value (x) :
    EquationAction.value (F.coordinatePoints L k lin C fixed aff S a b c v x) =
      b.symm x.val := rfl

/-- Proposition 21.9(4). All solutions in the finite chart correspond
bijectively to actual repairs of this very input. -/
def coordinateRepairs :
    {x // (M).D x = (M).rhs (a v)} ≃ Repair (F.frame v) L S :=
  (F.coordinatePoints L k lin C fixed aff S a b c v).trans
    (F.repairObjects L k lin same C fixed aff S v)

local notation "Φ" => F.coordinateRepairs L k lin same C fixed aff S a b c v

/-- Each forward operation uses the target kernel and the base at the
actual input, independently of any chosen representative of its replies. -/
theorem coordinateRepairs_op (x) (e : Edge V) :
    ((Φ) x).op e = (F.op v).base e ≫ arrow ((F.op v).iota ((b.symm x.val).val e)) :=
  F.repairObjects_op L k lin same C fixed aff S v _ e

/-- Reading back the ratios of actual lifts returns every decoded edge
value, including all free variables in the solution. -/
theorem coordinateRepairs_coord (x) : ((Φ) x).coord = (b.symm x.val).val :=
  (((Φ) x).coord_unique _ rfl).symm

/-- The inverse of the chart comparison encodes the entire scoped array
read from an arbitrary actual repair. -/
theorem coordinateRepairs_symm_val (R : Repair (F.frame v) L S) :
    ((Φ).symm R).val = b ⟨R.coord, R.admissible⟩ := rfl

include same

/-- Impossibility in the finite computation excludes *all* repairs in
the original groupoid, and conversely. -/
theorem coordinate_valid_none_iff :
    (M).Valid (a v) none ↔ ¬ Nonempty (Repair (F.frame v) L S) := by
  rw [Correction.valid_none, Correction.solvable_inCoordinates_iff,
    F.repair_iff L k lin same C fixed aff S v]

/-- The finite vector is valid exactly when its actual postcompositions
satisfy every prescribed comparison in the original frame. -/
theorem coordinate_valid_some_iff (x : Fin d → k) :
    (M).Valid (a v) (some x) ↔
      ∀ f, Operations.path ((F.op v).adjusted (b.symm x).val) (K.left f) ≫
        arrow ((F.frame v).compare f) =
        Operations.path ((F.op v).adjusted (b.symm x).val) (K.right f) := by
  rw [Correction.valid_some, Correction.equation_inCoordinates_iff]
  exact (F.actual_iff L k lin same C fixed aff S v (b.symm x)).symm

end SHIGURE.Ariadne.InputFamily
