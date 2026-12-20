import Formal.SHIGURE.Part6.RepairObservation.Restore.Actual

/-! # Both solver outcomes for an actual input

Proposition 21.9(4). The field solver uses `none` for impossibility.
Applying the actual action to its output must preserve that distinction.

## Implementation notes

Attach the equation to a successful numerical answer before computing
the lifts. The comparison with the full solution fiber is used in a
separate correctness proof, so executing the forward calculation does
not have to find an inverse of the action.
-/

namespace SHIGURE.Correction

variable {k X H Y W : Type*} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  (E : Correction k X H Y) (v : X) (f : {h // E.D h = E.rhs v} → W)
  (z : Option H) (hz : E.Valid v z)

/-- Apply an effective realization only when the solver returned a value. -/
def realizeAnswer : Option W :=
  (z.attachWith (fun h => E.D h = E.rhs v) fun h he =>
    (E.valid_some v h).mp (he ▸ hz)).map f

/-- Proposition 21.9. Failure of realization is exactly impossibility. -/
theorem realizeAnswer_none_iff :
    E.realizeAnswer v f z hz = none ↔ ¬ E.Solvable v := by
  cases z with
  | none => exact iff_of_true rfl hz
  | some h => exact iff_of_false (by intro e; cases e) (fun hn => hn ⟨h, hz⟩)

/-- The realized answer identifies its original input coordinates when
the forward action is the object map of a bijection. -/
theorem realizeAnswer_some_iff (e : {h // E.D h = E.rhs v} ≃ W)
    (hf : ∀ x, f x = e x) (w : W) :
    E.realizeAnswer v f z hz = some w ↔ z = some (e.symm w).val := by
  rw [realizeAnswer, show f = ⇑e from funext hf, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [e.symm_apply_apply]
    exact (Option.attachWith_eq_some_iff _).mp hx
  · intro out
    exact ⟨e.symm w, (Option.attachWith_eq_some_iff _).mpr out, e.apply_symm_apply w⟩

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
local notation "M" => Correction.inCoordinates (A) a b c

/-- Apply the field solver's answer at the actual input. The algorithm
postcomposes the references exactly in the successful branch. -/
def restoreOutput (v : P) (z : Option (Fin d → k)) (hz : (M).Valid (a v) z) :
    Option (Repair (F.frame v) L S) :=
  (M).realizeAnswer (a v) (F.repairOfCoordinates L k lin same C fixed aff S a b c v) z hz

local notation "output" => F.restoreOutput L k lin same C fixed aff S a b c
variable (v : P)

/-- Forgetting the lifts and proof fields gives exactly the operation
computed from the decoded vector and the base at this input. -/
theorem restoreOutput_op (z hz) :
    (output v z hz).map Repair.op =
      z.map fun x => (F.op 0).applyCoordinates L k S b x (F.op v).base := by
  cases z <;> rfl

/-- The failure branch is correct in both directions on actual repairs. -/
theorem restoreOutput_none_iff (z hz) :
    output v z hz = none ↔ ¬ Nonempty (Repair (F.frame v) L S) :=
  ((M).realizeAnswer_none_iff (a v) (F.repairOfCoordinates L k lin same C fixed aff S a b c v)
    z hz).trans (F.coordinate_valid_none_iff L k lin same C fixed aff S a b c v)

/-- Success returns the unique actual repair with exactly these
coordinates. This detects every free component of the computed vector. -/
theorem restoreOutput_some_iff (z hz) (R : Repair (F.frame v) L S) :
    output v z hz = some R ↔ z = some (b ⟨R.coord, R.admissible⟩) :=
  (M).realizeAnswer_some_iff (a v) (F.repairOfCoordinates L k lin same C fixed aff S a b c v)
    z hz (F.coordinateRepairs L k lin same C fixed aff S a b c v)
      (F.repairOfCoordinates_eq L k lin same C fixed aff S a b c v) R

end SHIGURE.Ariadne.InputFamily
