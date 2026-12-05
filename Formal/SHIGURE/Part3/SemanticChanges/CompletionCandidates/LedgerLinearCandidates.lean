import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalLinearMatrices
import Formal.SHIGURE.Part3.SemanticChanges.CopyingLedgerModelExamples

/-! # Independent linear ledger candidates

Example 8.7 quantifies over three independently supplied natural linear
families on every coefficient algebra. Matrix extraction recovers all six
entries. The two scalar equations are exactly preservation of the actual
parameterized ledger primitives, with compaction translated to the empty word.

## Implementation notes

Lifted finite indices keep the independent natural linear families in the
coefficient universe. Native ledger states remain the original two-coordinate
functions; the explicit lift and coordinate readout preserve these carriers.
-/

universe u
noncomputable section

namespace SHIGURE.SemanticChanges.CompletionCandidates

open CategoryTheory ConstrainedChanges.PolynomialNaturalMaps
open CopyingProjectionExamples

variable (R : Type u) [CommRing R]

/-- The three semantic inputs, before any coefficients or preservation are chosen. -/
@[ext] structure LedgerRawData where
  /-- The independently supplied natural linear state readout. -/
  p : NaturalLinearMap R (ULift.{u} (Fin 2)) (ULift.{u} (Fin 1))
  /-- The independently supplied natural linear update direction. -/
  i : NaturalLinearMap R (ULift.{u} (Fin 1)) (ULift.{u} (Fin 2))
  /-- The independently supplied natural linear compaction direction. -/
  j : NaturalLinearMap R (ULift.{u} (Fin 1)) (ULift.{u} (Fin 2))

namespace LedgerRawData

variable {R}

/-- The independently supplied readout on an arbitrary coefficient algebra. -/
def read (D : LedgerRawData R) (S : Type u) [CommRing S] [Algebra R S]
    (v : Fin 2 → S) : S := D.p.app S (fun k => v k.down) ⟨0⟩

/-- Apply and compact retain their original external parameter. -/
def step (D : LedgerRawData R) (S : Type u) [CommRing S] [Algebra R S] :
    CopyingLedgerExamples.OperationName.{u} → (Fin 2 → S) → S → (Fin 2 → S)
  | .apply, v, a => v + fun k => D.i.app S (fun _ => a) ⟨k⟩
  | .compact, v, a => v + fun k => D.j.app S (fun _ => a) ⟨k⟩

/-- The literal Part I source model, independently of admissibility. -/
def sourceModel (D : LedgerRawData R) (S : Type u) [CommRing S] [Algebra R S] :
    Model (theory CopyingLedgerExamples.OperationName.{u}) := model (D.step S) (D.read S)

/-- State is read by p; parameter and value retain their fixed identity maps. -/
def nativeMaps (D : LedgerRawData R) (S : Type u) [CommRing S] [Algebra R S] :
    CarrierMaps CopyingLedgerExamples.interpretation (D.sourceModel S)
      (CopyingLedgerExamples.atomicModel S) := carrierMaps (D.read S)

/-- Independent all-algebra splitting and kernel conditions. -/
def Admissible (D : LedgerRawData R) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S],
    (∀ a : S, D.read S (fun k => D.i.app S (fun _ => a) ⟨k⟩) = a) ∧
    (∀ a : S, D.read S (fun k => D.j.app S (fun _ => a) ⟨k⟩) = 0)

/-- The target identity translation evaluates exactly at its original native primitive graph. -/
private theorem atomic_operation_evaluates (S : Type u) [CommRing S]
    (op : Operation (signature CopyingLedgerExamples.TargetOperation.{u}))
    (xs : Assignment (CopyingLedgerExamples.atomicModel S).obj.carrier op.arity.inputs)
    (y : (CopyingLedgerExamples.atomicModel S).obj.carrier op.arity.output) :
    ((Translation.identity (signature CopyingLedgerExamples.TargetOperation.{u})).operation op).Evaluates
      (CopyingLedgerExamples.atomicModel S).obj (xs.mapSorts id) y ↔
        (CopyingLedgerExamples.atomicModel S).obj.Graph op xs y := by
  apply Term.evaluates_app_at op (fun k => .var (k.mapSorts id))
    (CopyingLedgerExamples.atomicModel S).obj (xs.mapSorts id) xs ?_ y
  intro s k
  exact (Term.evaluates_var_iff _ _ _ _).2 (Assignment.mapSorts_apply id xs k)

/-- The original translated primitive predicate is precisely pi=1 and pj=0
on this coefficient algebra. The read quantity is preserved as well. -/
theorem native_preserves_iff (D : LedgerRawData R)
    (S : Type u) [CommRing S] [Algebra R S] :
    PrimitivePreserves CopyingLedgerExamples.interpretation (D.sourceModel S)
      (CopyingLedgerExamples.atomicModel S) (D.nativeMaps S) ↔
      (∀ a : S, D.read S (fun k => D.i.app S (fun _ => a) ⟨k⟩) = a) ∧
      (∀ a : S, D.read S (fun k => D.j.app S (fun _ => a) ⟨k⟩) = 0) := by
  have hp0 : D.read S (0 : Fin 2 → S) = 0 := by
    change (D.p.app S) (0 : ULift.{u} (Fin 2) → S) (⟨0⟩ : ULift.{u} (Fin 1)) = 0
    exact congrFun (map_zero (D.p.app S)) (⟨0⟩ : ULift.{u} (Fin 1))
  constructor
  · intro h
    constructor
    · intro a
      let xs : Assignment (D.sourceModel S).obj.carrier [.state, .parameter] :=
        Assignment.cons (0 : Fin 2 → S) (Assignment.cons a Assignment.empty)
      have he := h.total .apply xs
      have hg := (atomic_operation_evaluates S (.total PUnit.unit)
        (xs.map (D.nativeMaps S)) _).1 he
      have hv := ((Structure.graph_total_iff _ _ _ _).1 hg).symm
      change D.read S ((0 : Fin 2 → S) + fun k => D.i.app S (fun _ => a) ⟨k⟩) =
        D.read S (0 : Fin 2 → S) + a at hv
      simpa only [zero_add, hp0] using hv
    · intro a
      let xs : Assignment (D.sourceModel S).obj.carrier [.state, .parameter] :=
        Assignment.cons (0 : Fin 2 → S) (Assignment.cons a Assignment.empty)
      have hv := ((Term.evaluates_var_iff _ _ _ _).1 (h.total .compact xs)).symm
      change D.read S ((0 : Fin 2 → S) + fun k => D.j.app S (fun _ => a) ⟨k⟩) =
        D.read S (0 : Fin 2 → S) at hv
      simpa only [zero_add, hp0] using hv
  · rintro ⟨hi, hj⟩
    have step_apply (v : Fin 2 → S) (a : S) :
        D.read S (D.step S .apply v a) = D.read S v + a := by
      change D.p.app S ((fun k => v k.down) + D.i.app S (fun _ => a)) ⟨0⟩ = _
      rw [map_add, Pi.add_apply]
      exact congrArg (D.read S v + ·) (hi a)
    have step_compact (v : Fin 2 → S) (a : S) :
        D.read S (D.step S .compact v a) = D.read S v := by
      change D.p.app S ((fun k => v k.down) + D.j.app S (fun _ => a)) ⟨0⟩ = _
      rw [map_add, Pi.add_apply]
      change D.read S v + D.read S (fun k => D.j.app S (fun _ => a) ⟨k⟩) = _
      rw [hj, add_zero]
    refine ⟨?_, (fun r => nomatch r), (fun p => nomatch p),
      (fun p => nomatch p), ?_⟩
    · intro e xs
      cases e with
      | apply =>
        apply (atomic_operation_evaluates S (.total PUnit.unit)
          (xs.map (D.nativeMaps S)) _).2
        exact (Structure.graph_total_iff _ _ _ _).2
          (step_apply xs.head xs.tail.head).symm
      | compact =>
        apply (Term.evaluates_var_iff _ _ _ _).2
        exact (step_compact xs.head xs.tail.head).symm
    · intro q xs
      apply (atomic_operation_evaluates S (.quantity q)
        (xs.map (D.nativeMaps S)) _).2
      exact (Structure.graph_quantity_iff _ _ _ _).2 rfl

/-- Admissibility uses the actual primitive predicate on every algebra. -/
theorem admissible_iff_native_preserves (D : LedgerRawData R) :
    D.Admissible ↔ ∀ (S : Type u) [CommRing S] [Algebra R S],
      PrimitivePreserves CopyingLedgerExamples.interpretation (D.sourceModel S)
        (CopyingLedgerExamples.atomicModel S) (D.nativeMaps S) := by
  constructor
  · intro h S _ _
    exact (D.native_preserves_iff S).2 (h S)
  · intro h S _ _
    exact (D.native_preserves_iff S).1 (h S)

end LedgerRawData

/-- All independent natural linear ledger data satisfying preservation. -/
abbrev LedgerLinearData := {D : LedgerRawData R // D.Admissible}

/-- All six coefficient candidates, without a fixed projection or a field assumption. -/
abbrev LedgerCoefficients :=
  {x : Fin 6 → R // x 0 * x 2 + x 1 * x 3 = 1 ∧ x 0 * x 4 + x 1 * x 5 = 0}

variable {R}

/-- Evaluation uses the completed all-algebra matrix correspondence. -/
def ledgerRawOfCoefficients (x : Fin 6 → R) : LedgerRawData R where
  p := evaluateMatrix (fun (_ : ULift.{u} (Fin 1)) (k : ULift.{u} (Fin 2)) => ![x 0, x 1] k.down)
  i := evaluateMatrix (fun (k : ULift.{u} (Fin 2)) (_ : ULift.{u} (Fin 1)) => ![x 2, x 3] k.down)
  j := evaluateMatrix (fun (k : ULift.{u} (Fin 2)) (_ : ULift.{u} (Fin 1)) => ![x 4, x 5] k.down)

/-- Extraction reads every original independent matrix entry. -/
def ledgerRawCoefficients (D : LedgerRawData R) : Fin 6 → R :=
  ![extractMatrix D.p ⟨0⟩ ⟨0⟩, extractMatrix D.p ⟨0⟩ ⟨1⟩,
    extractMatrix D.i ⟨0⟩ ⟨0⟩, extractMatrix D.i ⟨1⟩ ⟨0⟩,
    extractMatrix D.j ⟨0⟩ ⟨0⟩, extractMatrix D.j ⟨1⟩ ⟨0⟩]

/-- Extracting coefficients from the evaluated natural maps recovers the original six-entry
tuple. -/
@[simp] theorem ledgerRawCoefficients_of (x : Fin 6 → R) :
    ledgerRawCoefficients (ledgerRawOfCoefficients x) = x := by
  funext k
  fin_cases k <;> simp [ledgerRawCoefficients, ledgerRawOfCoefficients,
    extractMatrix_evaluateMatrix]

/-- Evaluating extracted matrices recovers all three independently supplied natural maps. -/
@[simp] theorem ledgerRawOfCoefficients_extract (D : LedgerRawData R) :
    ledgerRawOfCoefficients (ledgerRawCoefficients D) = D := by
  apply LedgerRawData.ext
  · apply (matrixEquiv (R := R) (ι := ULift.{u} (Fin 2)) (κ := ULift.{u} (Fin 1))).symm.injective
    change extractMatrix (evaluateMatrix _) = extractMatrix D.p
    rw [extractMatrix_evaluateMatrix]
    ext a b
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    fin_cases a
    fin_cases b <;> rfl
  · apply (matrixEquiv (R := R) (ι := ULift.{u} (Fin 1)) (κ := ULift.{u} (Fin 2))).symm.injective
    change extractMatrix (evaluateMatrix _) = extractMatrix D.i
    rw [extractMatrix_evaluateMatrix]
    ext a b
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    fin_cases a <;> fin_cases b <;> rfl
  · apply (matrixEquiv (R := R) (ι := ULift.{u} (Fin 1)) (κ := ULift.{u} (Fin 2))).symm.injective
    change extractMatrix (evaluateMatrix _) = extractMatrix D.j
    rw [extractMatrix_evaluateMatrix]
    ext a b
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    fin_cases a <;> fin_cases b <;> rfl

/-- All raw triples, including nonpreserving triples, have exactly six entries. -/
def ledgerRawEquiv : (Fin 6 → R) ≃ LedgerRawData R where
  toFun := ledgerRawOfCoefficients
  invFun := ledgerRawCoefficients
  left_inv := ledgerRawCoefficients_of
  right_inv := ledgerRawOfCoefficients_extract

/-- The actual projection on every coefficient algebra uses the original a and b coefficients. -/
@[simp] theorem ledger_p_app (x : Fin 6 → R)
    (S : Type u) [CommRing S] [Algebra R S] (v : Fin 2 → S) :
    (ledgerRawOfCoefficients x).read S v =
      algebraMap R S (x 0) * v 0 + algebraMap R S (x 1) * v 1 := by
  change (∑ k : ULift.{u} (Fin 2), algebraMap R S (![x 0, x 1] k.down) * v k.down) = _
  have reindex := Fintype.sum_equiv Equiv.ulift
    (fun k : ULift.{u} (Fin 2) => algebraMap R S (![x 0, x 1] k.down) * v k.down)
    (fun k : Fin 2 => algebraMap R S (![x 0, x 1] k) * v k) (fun _ => rfl)
  exact reindex.trans (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one])

/-- The actual splitting map uses the original c and d coefficients on every coefficient
algebra. -/
@[simp] theorem ledger_i_app (x : Fin 6 → R)
    (S : Type u) [CommRing S] [Algebra R S] (a : S) :
    (fun k : Fin 2 => (ledgerRawOfCoefficients x).i.app S (fun _ => a) ⟨k⟩) =
      ![algebraMap R S (x 2) * a, algebraMap R S (x 3) * a] := by
  funext k
  fin_cases k <;> simp [ledgerRawOfCoefficients, evaluateMatrix,
    Matrix.mulVec, dotProduct]

/-- The actual compaction map uses the original r and s coefficients on every coefficient
algebra. -/
@[simp] theorem ledger_j_app (x : Fin 6 → R)
    (S : Type u) [CommRing S] [Algebra R S] (a : S) :
    (fun k : Fin 2 => (ledgerRawOfCoefficients x).j.app S (fun _ => a) ⟨k⟩) =
      ![algebraMap R S (x 4) * a, algebraMap R S (x 5) * a] := by
  funext k
  fin_cases k <;> simp [ledgerRawOfCoefficients, evaluateMatrix,
    Matrix.mulVec, dotProduct]

/-- Necessity tests the original maps at 1 over R; sufficiency holds on every
R-algebra, rather than just on the base ring's points. -/
theorem ledger_admissible_iff (x : Fin 6 → R) :
    (ledgerRawOfCoefficients x).Admissible ↔
      x 0 * x 2 + x 1 * x 3 = 1 ∧ x 0 * x 4 + x 1 * x 5 = 0 := by
  constructor
  · intro h
    have hi := (h R).1 1
    have hj := (h R).2 1
    simpa only [ledger_i_app, ledger_j_app, ledger_p_app,
      Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply,
      mul_one] using And.intro hi hj
  · rintro ⟨hi, hj⟩ S _ _
    have hiS : algebraMap R S (x 0) * algebraMap R S (x 2) +
        algebraMap R S (x 1) * algebraMap R S (x 3) = 1 := by
      simpa only [map_add, map_mul, map_one] using congrArg (algebraMap R S) hi
    have hjS : algebraMap R S (x 0) * algebraMap R S (x 4) +
        algebraMap R S (x 1) * algebraMap R S (x 5) = 0 := by
      simpa only [map_add, map_mul, map_zero] using congrArg (algebraMap R S) hj
    constructor
    · intro a
      rw [ledger_i_app, ledger_p_app]
      change algebraMap R S (x 0) * (algebraMap R S (x 2) * a) +
        algebraMap R S (x 1) * (algebraMap R S (x 3) * a) = a
      calc
        _ = (algebraMap R S (x 0) * algebraMap R S (x 2) +
          algebraMap R S (x 1) * algebraMap R S (x 3)) * a := by ring
        _ = a := by rw [hiS, one_mul]
    · intro a
      rw [ledger_j_app, ledger_p_app]
      change algebraMap R S (x 0) * (algebraMap R S (x 4) * a) +
        algebraMap R S (x 1) * (algebraMap R S (x 5) * a) = 0
      calc
        _ = (algebraMap R S (x 0) * algebraMap R S (x 4) +
          algebraMap R S (x 1) * algebraMap R S (x 5)) * a := by ring
        _ = 0 := by rw [hjS, zero_mul]

/-- Example 8.7's full six-entry object correspondence, with whole-map inverses. -/
def ledgerLinearEquiv : LedgerCoefficients R ≃ LedgerLinearData R :=
  ledgerRawEquiv.subtypeEquiv (fun x => (ledger_admissible_iff x).symm)

namespace LedgerLinearData

/-- Every candidate yields the original Part I model arrow on every test algebra. -/
def nativeArrow (D : LedgerLinearData R)
    (S : Type u) [CommRing S] [Algebra R S] :
    D.val.sourceModel S ⟶ CopyingLedgerExamples.interpretation.pullback.obj
      (CopyingLedgerExamples.atomicModel S) :=
  ((D.val.admissible_iff_native_preserves).1 D.property S).toModelHom

/-- Reconstructing the native arrow retains each original carrier map unchanged. -/
@[simp] theorem nativeArrow_apply (D : LedgerLinearData R)
    (S : Type u) [CommRing S] [Algebra R S] (s)
    (v : (D.val.sourceModel S).obj.carrier s) :
    (D.nativeArrow S).hom.onSort s v = D.val.nativeMaps S s v := rfl

end LedgerLinearData

end SHIGURE.SemanticChanges.CompletionCandidates
