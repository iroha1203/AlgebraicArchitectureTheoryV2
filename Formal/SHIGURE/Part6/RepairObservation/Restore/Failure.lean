import Formal.SHIGURE.Part6.RepairObservation.Restore.Decoder
import Formal.SHIGURE.Part6.RepairObservation.Linear.Native

/-! # The rejected numerical plan on the actual family

Proposition 21.9(3–4). Failure to find a plan produces two
indistinguishable original inputs with no common numerical answer.

## Implementation notes

Decode the returned point and displacement using the input chart.
A replay argument refutes procedures with values in the original
module. Reading back the lift ratios of arbitrary repairs also
separates all their numerical corrections. The second input may
still be repairable by a different correction.
-/

namespace SHIGURE.Correction
open Matrix Query.Decision

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)
  [DecidableEq k] [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)
  {w u : Fin n → k}

/-- A returned point and displacement witness failure in the original
known fiber, even against adaptive procedures with arbitrary outputs
in the original correction module or the impossibility symbol. -/
theorem solveInCoordinates_failure
    (plan : E.solveInCoordinates a b c i L s query cols all = .inl (w, u)) :
    let x := a.symm w
    let y := a.symm u
    L x = s ∧ L y = 0 ∧ L (x + y) = s ∧ (∀ j, query j (x + y) = query j x) ∧
      E.Solvable x ∧ E.B y ≠ 0 ∧ (¬ ∃ z, E.Valid x z ∧ E.Valid (x + y) z) ∧
      ¬ ∃ r, Correct (fun j (v : {v // L v = s}) => query j v.val)
        (fun v => E.Valid v.val) r := by
  obtain ⟨_, hw, hu, hwu, _, reply, sol, move, pair⟩ :=
    Effective.solveNumerical_negative _ _ _ _ _ _ cols all plan
  have hx := (coordinateMatrix_eq_iff a i L w s).mp hw
  have hy := (coordinateMatrix_eq_iff a i L u 0).mp ((map_zero i).symm ▸ hu)
  have hxy := (coordinateMatrix_eq_iff a i L (w + u) s).mp hwu
  rw [map_add] at hxy
  have agrees (j : J) : query j (a.symm w + a.symm u) = query j (a.symm w) := by
    rw [← a.symm.map_add, ← coordinateRows_mulVec, ← coordinateRows_mulVec, reply]
  have soluble : E.Solvable (a.symm w) := by
    rw [← E.solvable_inCoordinates_iff a b c, a.apply_symm_apply]
    exact sol
  have moved : E.B (a.symm u) ≠ 0 := by
    rw [ne_eq, ← E.input_inCoordinates_iff a b c, a.apply_symm_apply]
    exact move
  have invalid : ¬ ∃ z, E.Valid (a.symm w) z ∧ E.Valid (a.symm w + a.symm u) z := by
    rintro ⟨z, hz, hz'⟩
    have h := (E.valid_encode_iff a b c _ _).mpr hz
    have h' := (E.valid_encode_iff a b c _ _).mpr hz'
    rw [a.apply_symm_apply] at h
    rw [← a.symm.map_add, a.apply_symm_apply] at h'
    exact pair ⟨z.map b, h, h'⟩
  refine ⟨hx, hy, hxy, agrees, soluble, moved, invalid, ?_⟩
  rintro ⟨r, ok⟩
  obtain ⟨js, z, run, hz⟩ := ok ⟨_, hx⟩
  exact invalid ⟨z, hz, ok.valid_of_agree (y := ⟨_, hxy⟩) run fun j _ => (agrees j).symm⟩

end SHIGURE.Correction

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
variable {I J : Type*} [AddCommGroup I] [Module k I] {t : ℕ}
  (i : I ≃ₗ[k] (Fin t → k)) (known : P →ₗ[k] I) (s : I)
  (query : J → P →ₗ[k] k) [DecidableEq k] [DecidableEq J]
  {cols : List J} (all : ∀ j, j ∈ cols) {w u : Fin l → k}

include same in
/-- The two original inputs agree on every permitted question. The
first admits an actual repair, but no pair of actual repairs can use
the same correction vector on both. -/
theorem rejected_separates
    (plan : (A).solveInCoordinates a b c i known s query cols all = .inl (w, u)) :
    let x := a.symm w
    let y := a.symm u
    known x = s ∧ known y = 0 ∧ known (x + y) = s ∧
      (∀ j, query j (x + y) = query j x) ∧ Nonempty (Repair (F.frame x) L S) ∧
      (¬ ∃ z, (A).Valid x z ∧ (A).Valid (x + y) z) ∧
      ∀ (R : Repair (F.frame x) L S) (T : Repair (F.frame (x + y)) L S), R.coord ≠ T.coord := by
  obtain ⟨hx, hy, hxy, agrees, sol, _, pair, _⟩ :=
    (A).solveInCoordinates_failure a b c i known s query cols all plan
  refine ⟨hx, hy, hxy, agrees, (F.repair_iff L k lin same C fixed aff S _).mpr sol, pair, ?_⟩
  intro R T eq
  have valid (v : P) (U : Repair (F.frame v) L S) :
      (A).Valid v (some ⟨U.coord, U.admissible⟩) :=
    EquationAction.equation ((F.repairObjects L k lin same C fixed aff S v).symm U)
  apply pair
  refine ⟨_, valid _ R, ?_⟩
  have sameCoord : (⟨R.coord, R.admissible⟩ : edges L (R := F.op 0) k S) =
      ⟨T.coord, T.admissible⟩ := Subtype.ext eq
  rw [sameCoord]
  exact valid _ T

end SHIGURE.Ariadne.InputFamily
