import Formal.SHIGURE.Part6.RepairObservation.Charts.Matrices
import Formal.SHIGURE.Part6.RepairObservation.Linear.Static

/-! # Named questions for the regular systems of Theorem 21.12

## Implementation notes

A question specifies a family of row indices of the primitive observation
matrix. Its answer is one vector with these coordinates. One invocation counts once
regardless of the dimension of the answer. Different questions may
share rows. Empty blocks, repeated rows, and empty menus are allowed.
-/

noncomputable section

namespace SHIGURE.RepairCharts.Equations

open Matrix Query Query.Decision

variable {I N P H Ω J : Type*} {D : J → Type*}
  {R T : Type*} [CommRing R] [CommRing T]
  (E : Equations R I N P H Ω) (row : ∀ j, D j → Ω)

/-- The coordinates of the complete answer to a set of named questions. -/
abbrev Coordinates (D : J → Type*) (s : Set J) := Σ j : s, D j.val

/-- Read the primitive row for a coordinate in the combined answer. -/
def coordinate (s : Set J) (p : Coordinates D s) : Ω := row p.1.val p.2

/-- Restrict only the rows of O, leaving the repair and known equations fixed. -/
def bundle (s : Set J) : Equations R I N P H (Coordinates D s) :=
  { E with O := E.O.submatrix (coordinate row s) id }

/-- The order of selecting questions and changing coefficients does not matter. -/
theorem map_bundle (s : Set J) (φ : R →+* T) :
    (E.bundle row s).map φ = (E.map φ).bundle row s := rfl

/-- In particular the blocks used in the geometric partition are the
actual questions on the residue problem. -/
theorem bundle_atPoint (s : Set J) (t : PrimeSpectrum R) :
    (E.bundle row s).atPoint t = (E.atPoint t).bundle row s := rfl

variable [Fintype N]

/-- All solutions of the known affine equations, including the empty case. -/
def inputs : Set (N → R) := {v | E.L *ᵥ v = E.s}

/-- Each known input centers the affine space on the kernel of L. -/
theorem shape : ∀ x : E.inputs, ∀ v, v ∈ E.inputs ↔ v - x.val ∈ E.L.mulVecLin.ker :=
  Correction.known E.L.mulVecLin E.s

/-- One named linear question, with its whole tuple as the reply. -/
def question (j : J) : (N → R) →ₗ[R] (D j → R) :=
  (E.O.submatrix (row j) id).mulVecLin

/-- The deterministic rules use these evaluations on the actual known fiber. -/
abbrev ask := Correction.ask E.inputs (E.question row)

/-- Evaluation on any given coordinate agrees with the primitive matrix row. -/
theorem question_apply (j : J) (v : N → R) (d : D j) :
    E.question row j v d = (E.O *ᵥ v) (row j d) := rfl

/-- Equation (21.9) evaluated at the very same input as the query history. -/
theorem observe_apply (s : Set J) (x : E.inputs) (j : s) (d : D j.val) :
    observe (E.ask row) s x j d = ((E.bundle row s).O *ᵥ x.val) ⟨j, d⟩ := rfl

variable [Fintype H]

/-- The original correction problem with allowed columns and signed data. -/
def problem : Correction R (N → R) (H → R) (P → R) :=
  ⟨E.D.mulVecLin, E.B.mulVecLin, E.b⟩

/-- A decision must give the true feasibility status of this input. -/
abbrev decision (x : E.inputs) := E.problem.Decision x.val

/-- A numerical answer returns an actual correction or the failure symbol. -/
abbrev numerical (x : E.inputs) := E.problem.Valid x.val

/-- The optimal adaptive costs on the given known fiber, with every
repetition charged by the history semantics of §20.4. -/
def costs : ℕ∞ × ℕ∞ :=
  (adaptiveCount (E.ask row) E.decision, adaptiveCount (E.ask row) E.numerical)

end SHIGURE.RepairCharts.Equations
