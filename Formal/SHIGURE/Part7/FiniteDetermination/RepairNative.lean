import Formal.SHIGURE.Part7.FiniteDetermination.RepairEncoding
import Formal.SHIGURE.Part7.FiniteDetermination.RepairAlgorithm
import Formal.SHIGURE.Part7.FiniteDetermination.RepairInfeasible
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native
import Formal.SHIGURE.Part6.RepairObservation.Restore.Equation

/-! # The computed matrices and actual repairs (Theorem 23.2)

## Implementation notes

Apply Proposition 21.2 at every original input and every permission set.
Its hypotheses are the common linear transports and affine defect of
Construction 21.1. The finite charts are for the input spaces of the
restriction and differential maps. No basis of permissible vertices or
comparison map to repairs has to be provided.

The numerical algorithm consumes matrices and a demand. All uses of
actual lifts, defect ratios and the original repair equivalence occur in
the proofs identifying its output. In particular, the algorithm needs
no procedure to search through actual repairs or their automorphisms.
-/

namespace SHIGURE.Ariadne.InputFamily

open CategoryTheory Quiver Matrix Freeze Space EquationAction RepairMatrices Correction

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
  {nv nf ne nh ny : ℕ}
  (a : (F.op 0).C0 ≃ₗ[k] (Fin nv → k))
  (c : L.P.C0 (F.op 0) ≃ₗ[k] (Fin nf → k))
  (z : (F.op 0).C1 ≃ₗ[k] (Fin ne → k))
  (b : edges L (R := F.op 0) k S ≃ₗ[k] (Fin nh → k))
  (y : G2 k L.P (F.op 0) ≃ₗ[k] (Fin ny → k))

local notation "U" => edges L (R := F.op 0) k S
local notation "Δ₁" => edgeD L k lin S
local notation "A" => F.correctionProblem L k lin C fixed aff S
local notation "R" => F.rhs L k C fixed aff v

/-- The finite affine demand is obtained from the input matrix and constant term in (21.1).
Other conclusions accept the signed face coordinates directly, without a chart on all inputs. -/
theorem repair_matrix_demand {np : ℕ} (g : P ≃ₗ[k] (Fin np → k)) :
    y (R) = y (F.baseTerm L k (fixed 0)) + coordinateMatrix g y (F.inputMap L k C fixed aff) *ᵥ
      g v := by
  rw [coordinateMatrix_encode]
  exact map_add y (F.baseTerm L k (fixed 0)) (F.inputMap L k C fixed aff v)

local notation "M" => F.repairSystem L k lin S a c z b y

variable [DecidableEq k]

include same in
/-- The successful branch of Theorem 23.2 is taken exactly at the inputs with actual repairs.
Its origin decodes to an actual correction. -/
theorem repair_matrix_success :
    Nonempty (Repair (F.frame v) L S) ↔
      ∃ x₀, (M).run (y (R)) = .inl ((M).table x₀) ∧ (M).D *ᵥ x₀ = y (R) := by
  exact (F.repair_iff L k lin same C fixed aff S v).trans
    ((encode_solvable (A) b y v).trans ((M).run_success (y (R))))

include same in
/-- Theorem 23.2. Each successful output describes every actual repair exactly once.
Its rows read the parameter vector from the ratios of the original and repaired lifts. -/
theorem repair_matrix_corrections {T : RepairMatrices.Tables k nv nh}
    (h : (M).run (y (R)) = .inl T) :
    ∃ E : (Fin T.free → k) ≃ Repair (F.frame v) L S,
      (∀ t, (E t).coord = (b.symm (T.origin + T.columns *ᵥ t)).val) ∧
      (∀ A' : Repair (F.frame v) L S,
        E.symm A' = T.read *ᵥ (b ⟨A'.coord, A'.admissible⟩ - T.origin)) := by
  obtain ⟨ht, h₀⟩ := (M).run_left h
  rw [ht]
  let g : {x // (M).D *ᵥ x = y (R)} ≃ {h : (U) // (Δ₁) h = R} :=
    b.symm.toEquiv.subtypeEquiv (fun x => coordinateMatrix_eq_iff b y (Δ₁) x (R))
  let F₀ := (solutionCoordinates (M).D h₀).trans g
  let F₁ := F₀.trans (points (Δ₁) (vertexD L k lin S) (F.differential_vertex L k lin S) (R))
  let E := F₁.trans (F.repairObjects L k lin same C fixed aff S v)
  exact ⟨E, fun t => ((E t).coord_unique _ rfl).symm, fun _ => rfl⟩

include same in
/-- Theorem 23.2. On failure, the computed row detects the original signed defect,
annihilating every actual permissible path difference. -/
theorem repair_matrix_failure :
    (¬ Nonempty (Repair (F.frame v) L S)) ↔
      ∃ ψ, (M).run (y (R)) = .inr ψ ∧
        ψ ᵥ* (M).D = 0 ∧ ψ ⬝ᵥ y (R) ≠ 0 ∧
        (originalRow y ψ).comp (Δ₁) = 0 ∧ originalRow y ψ (R) ≠ 0 := by
  rw [F.repair_iff L k lin same C fixed aff S v, row_failure_iff (A) b y]
  exact exists_congr fun ψ => and_congr ((M).run_right (y (R)) ψ).symm Iff.rfl

end SHIGURE.Ariadne.InputFamily
