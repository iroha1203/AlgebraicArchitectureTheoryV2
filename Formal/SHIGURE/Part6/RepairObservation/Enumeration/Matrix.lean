import Formal.SHIGURE.Part6.RepairObservation.Enumeration.Outputs
import Formal.SHIGURE.Part6.RepairObservation.Linear.Questions
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Finite-field coordinate data for direct enumeration

## Implementation notes

Proposition 21.9(5) requires only the given field operations, equality,
lists of all scalars and all query indices, and the displayed finite
matrices. No kernel, quotient representative or solution basis is used
by the algorithm. Rows of the query matrix define precisely the linear
forms of Section 21.3, restricted to the known input fiber.
-/

namespace SHIGURE.Query.Enumeration

open Matrix

/-- Proposition 21.9. Coordinates of the equation, known information and
allowed measurements. All four vector dimensions may vanish. -/
structure Coordinates (K J : Type*) (n d m l : ℕ) where
  /-- Differential on the allowed correction coordinates. -/
  D : Matrix (Fin m) (Fin d) K
  /-- Dependence of the right hand side on the unknown input. -/
  B : Matrix (Fin m) (Fin n) K
  /-- Constant part of the right hand side. -/
  b : Fin m → K
  /-- Matrix of the known readings. -/
  L : Matrix (Fin l) (Fin n) K
  /-- Values of the known readings. -/
  s : Fin l → K
  /-- One linear form per available question. -/
  Q : Matrix J (Fin n) K

namespace Coordinates

variable {K J : Type*} [Field K] {n d m l : ℕ} (M : Coordinates K J n d m l)

/-- The correction equation from the supplied coordinates. -/
def system : Correction K (Fin n → K) (Fin d → K) (Fin m → K) :=
  ⟨M.D.mulVecLin, M.B.mulVecLin, M.b⟩

/-- The input fiber with its prescribed known values. -/
def family : Set (Fin n → K) := {v | M.L *ᵥ v = M.s}

/-- The forms whose answers are available in Section 21.3. -/
def questions (j : J) : (Fin n → K) →ₗ[K] K :=
  (LinearMap.proj j).comp M.Q.mulVecLin

/-- The oracle for these forms on the actual input fiber. -/
abbrev oracle := Correction.ask M.family (A := fun _ => K) M.questions

/-- The computed response is the dot product with the requested row. -/
theorem oracle_apply (j : J) (v : M.family) : M.oracle j v = M.Q j ⬝ᵥ v.val := rfl

/-- Numerical success concerns the original equation in coordinates. -/
theorem valid_some (v : M.family) (h : Fin d → K) :
    M.system.Valid v.val (some h) ↔ M.D *ᵥ h = M.b + M.B *ᵥ v.val := Iff.rfl

variable [DecidableEq K] {field : List K}

/-- First enumerate all input vectors and then keep the known fiber. -/
def inputs (field : List K) : List M.family :=
  filterRows (vectors field n) (fun v => M.L *ᵥ v = M.s)

/-- Proposition 21.9(5). Every possible input occurs in the computed list. -/
theorem mem_inputs (scalars : ∀ a, a ∈ field) : ∀ v, v ∈ M.inputs field :=
  mem_filterRows (mem_vectors scalars n) (fun v => M.L *ᵥ v = M.s)

/-- Preprocessing returns an actual soluble point whenever one exists. -/
def status (field : List K) : Status M.family :=
  classify M.system Subtype.val (M.inputs field) (vectors field d)

/-- All correction vectors in the numerical output table, plus failure. -/
def replies (field : List K) (scalars : ∀ a, a ∈ field) (v : M.family) :
    List (Option (Fin d → K)) :=
  letI := numericalTest M.system (mem_vectors scalars d) (Subtype.val : M.family → _)
  outputs (fun x : M.family => M.system.Valid x.val) (withFailure (vectors field d)) v

/-- Proposition 21.9(5). The listed valid replies are exactly (21.4). -/
theorem mem_replies (scalars : ∀ a, a ∈ field) (v : M.family) (z : Option (Fin d → K)) :
    z ∈ M.replies field scalars v ↔ M.system.Valid v.val z := by
  letI := numericalTest M.system (mem_vectors scalars d) (Subtype.val : M.family → _)
  exact mem_outputs (fun x : M.family => M.system.Valid x.val)
    (mem_withFailure (mem_vectors scalars d))

variable [DecidableEq J] {cols : List J}

/-- Proposition 21.9(5). Compute the decision procedure from the field
table, finite matrices and query list. -/
def decision (scalars : ∀ a, a ∈ field) (columns : ∀ j, j ∈ cols) :
    Result M.family (fun _ : J => K) Bool :=
  decisionPlan M.system Subtype.val M.oracle columns (M.mem_inputs scalars)
    (mem_vectors scalars d)

/-- Proposition 21.9(5). Compute the numerical procedure from the
same data, returning values in the actual correction space. -/
def numerical (scalars : ∀ a, a ∈ field) (columns : ∀ j, j ∈ cols) :
    Result M.family (fun _ : J => K) (Option (Fin d → K)) :=
  numericalPlan M.system Subtype.val M.oracle columns (M.mem_inputs scalars)
    (mem_vectors scalars d)

end Coordinates
end SHIGURE.Query.Enumeration
