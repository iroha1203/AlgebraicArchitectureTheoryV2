import Formal.SHIGURE.Part7.LocalReconstruction.PolynomialComparisons
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerLinearCandidates

/-! # Reading the three maps and both updates of the split ledger

## Implementation notes

Example 22.6(1) retains finite graph tables on every test algebra. The three
linear graphs and the two parameterized state graphs are read separately.
The latter obey the two defining update formulas of Example 8.7. Testing
the translated operations uses the recorded states at every input. The two
scalar equations and the six entries are consequences of these tests.

The lifted indices are exactly those of the existing natural linear
families in Part 3. The external state remains a function on `Fin 2`.
-/

universe u

namespace SHIGURE.Reconstruction.SplitLedger

open Polynomial SemanticChanges SemanticChanges.CompletionCandidates
  ConstrainedChanges.PolynomialNaturalMaps

noncomputable section

/-- A free coordinate in the universe of the coefficient ring. -/
abbrev Slot (n : ℕ) := ULift.{u} (Fin n)

/-- Both operation names carry an external input over the selected algebra. -/
abbrev StepTables (R : Type u) [CommRing R] :=
  MapTable (fun t : CommAlgCat.{u} R × CopyingLedgerExamples.OperationName.{u} =>
    (Fin 2 → t.1) × t.1) (fun t => Fin 2 → t.1)

/-- Independent graphs before testing the translation to the single ledger. -/
@[ext] structure Raw (R : Type u) [CommRing R] where
  /-- The state projection, also used by the read quantity. -/
  p : LinearGraph R (Slot 2) (Slot 1)
  /-- The increment in each split coordinate. -/
  i : LinearGraph R (Slot 1) (Slot 2)
  /-- The compaction direction. -/
  j : LinearGraph R (Slot 1) (Slot 2)
  /-- The two whole operation graphs on the original state and parameter carriers. -/
  steps : StepTables R
  /-- The ledger update formulas before imposing preservation. -/
  formula (A : CommAlgCat.{u} R) (op : CopyingLedgerExamples.OperationName.{u})
      (v : Fin 2 → A) (a : A) :
    steps.apply (A, op) (v, a) =
      (LedgerRawData.mk p.natural i.natural j.natural).step A op v a

namespace Raw

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Assemble the three independent natural families. -/
def data (G : Raw R) : LedgerRawData R := ⟨G.p.natural, G.i.natural, G.j.natural⟩

/-- Apply must increment the total by the input. Compaction translates to the empty word. -/
def Preserves (G : Raw R) : Prop :=
  ∀ (A : CommAlgCat.{u} R) (v : Fin 2 → A) (a : A),
    G.data.read A (G.steps.apply (A, .apply) (v, a)) = G.data.read A v + a ∧
    G.data.read A (G.steps.apply (A, .compact) (v, a)) = G.data.read A v

/-- Read even nonpreserving candidates, retaining each parameter in its graph slot. -/
def read (D : LedgerRawData R) : Raw R where
  p := LinearGraph.read D.p
  i := LinearGraph.read D.i
  j := LinearGraph.read D.j
  steps := MapTable.read fun t z => D.step t.1 t.2 z.1 z.2
  formula A op v a := by simp only [MapTable.apply_read, LinearGraph.natural_read]

/-- An integer split has the correct update slot and excludes a different output.
Changing just the second increment to one breaks preservation on the same input. -/
theorem integer_slots :
    let A := CommAlgCat.of ℤ ℤ
    let G := read (ledgerRawOfCoefficients ![(1 : ℤ), 1, 1, 0, 1, -1])
    let H := read (ledgerRawOfCoefficients ![(1 : ℤ), 1, 1, 1, 1, -1])
    G.steps.graph (A, .apply) (0, 1) ![1, 0] ∧
      ¬ G.steps.graph (A, .apply) (0, 1) ![1, 1] ∧ ¬ H.Preserves := by
  intro A G H
  have h : G.steps.apply (A, .apply) (0, 1) = ![1, 0] := by
    simp only [G, read, MapTable.apply_read, LedgerRawData.step, zero_add, ledger_i_app]
    change ![algebraMap ℤ ℤ 1 * 1, algebraMap ℤ ℤ 0 * 1] = _
    simp
  refine ⟨(MapTable.graph_iff ..).2 h, fun e => zero_ne_one (congrFun
    (h.symm.trans ((MapTable.graph_iff ..).1 e)) 1), ?_⟩
  intro bad
  have b := (bad A 0 1).1
  simp only [H, data, read, LinearGraph.natural_read, MapTable.apply_read,
    LedgerRawData.step, zero_add, ledger_i_app] at b
  change algebraMap ℤ ℤ 1 * (algebraMap ℤ ℤ 1 * 1) +
    algebraMap ℤ ℤ 1 * (algebraMap ℤ ℤ 1 * 1) =
      algebraMap ℤ ℤ 1 * 0 + algebraMap ℤ ℤ 1 * 0 + 1 at b
  norm_num at b

/-- Reading and reassembling retains the entire natural family of each map.
Simplification cancels both conversions and leaves the original ledger data. -/
@[simp] theorem data_read (D : LedgerRawData R) : (read D).data = D := by
  simp only [read, data, LinearGraph.natural_read]

/-- The two observed state graphs at every algebra agree with the native updates. -/
theorem step (G : Raw R) (A : CommAlgCat.{u} R) (op : CopyingLedgerExamples.OperationName.{u})
    (v : Fin 2 → A) (a : A) :
    G.steps.apply (A, op) (v, a) = G.data.step A op v a :=
  G.formula A op v a

/-- This is an inverse on all finite tests, including the failed graph entries.
Simplification cancels both conversions and leaves the original graph table. -/
@[simp] theorem read_data (G : Raw R) : read G.data = G := by
  apply Raw.ext
  · exact LinearGraph.read_natural _
  · exact LinearGraph.read_natural _
  · exact LinearGraph.read_natural _
  · apply MapTable.ext
    rintro ⟨A, op⟩ ⟨v, a⟩
    simp only [read, MapTable.apply_read]
    exact (G.step A op v a).symm

/-- Raw candidates have exactly the independent semantic maps in Example 8.7. -/
def equiv : LedgerRawData R ≃ Raw R where
  toFun := read
  invFun := data
  left_inv := data_read
  right_inv := read_data

/-- By linearity, projection of an updated state is the original total plus the new term. -/
private theorem read_add (D : LedgerRawData R) (A : CommAlgCat.{u} R)
    (v w : Fin 2 → A) :
    D.read A (v + w) = D.read A v + D.read A w := by
  change D.p.app A ((fun k => v k.down) + (fun k => w k.down)) ⟨0⟩ = _
  rw [map_add]
  rfl

/-- Testing all states is equivalent to the two direction tests at the zero state. -/
theorem preserves_iff (G : Raw R) : G.Preserves ↔ G.data.Admissible := by
  have e (A : CommAlgCat.{u} R) (v : Fin 2 → A) (a : A) :
      (G.data.read A (G.steps.apply (A, .apply) (v, a)) = G.data.read A v + a ∧
        G.data.read A (G.steps.apply (A, .compact) (v, a)) = G.data.read A v) ↔
      (G.data.read A (fun k => G.data.i.app A (fun _ => a) ⟨k⟩) = a ∧
        G.data.read A (fun k => G.data.j.app A (fun _ => a) ⟨k⟩) = 0) := by
    rw [G.step A .apply v a, G.step A .compact v a]
    change (G.data.read A (v + fun k => G.data.i.app A (fun _ => a) ⟨k⟩) = _ ∧
      G.data.read A (v + fun k => G.data.j.app A (fun _ => a) ⟨k⟩) = _) ↔ _
    simp only [read_add, add_right_inj, add_eq_left]
  constructor
  · intro h A _ _
    have t (a : A) := (e (CommAlgCat.of R A) 0 a).mp (h (CommAlgCat.of R A) 0 a)
    exact ⟨fun a => (t a).1, fun a => (t a).2⟩
  · intro h A v a
    exact (e A v a).mpr ⟨(h A).1 a, (h A).2 a⟩

/-- The two observed state tests are exactly the original Part I primitive predicate,
with the shared parameter and observed-value maps fixed. -/
theorem native_iff (G : Raw R) :
    G.Preserves ↔ ∀ (A : Type u) [CommRing A] [Algebra R A],
      PrimitivePreserves CopyingLedgerExamples.interpretation (G.data.sourceModel A)
        (CopyingLedgerExamples.atomicModel A) (G.data.nativeMaps A) :=
  G.preserves_iff.trans G.data.admissible_iff_native_preserves

/-- The first integer example preserves every native primitive, even after base change. -/
theorem integer_preserves :
    (read (ledgerRawOfCoefficients ![(1 : ℤ), 1, 1, 0, 1, -1])).Preserves := by
  rw [preserves_iff, data_read, ledger_admissible_iff]
  change (1 : ℤ) * 1 + 1 * 0 = 1 ∧ (1 : ℤ) * 1 + 1 * (-1) = 0
  norm_num

/-- Read the six coefficients `(a,b,c,d,r,s)` in the order of Example 8.7. -/
def coefficients (G : Raw R) := ledgerRawCoefficients G.data

/-- Reading the full graphs is equivalent to giving six independent entries. -/
def entries : (Fin 6 → R) ≃ Raw R := ledgerRawEquiv.trans equiv

/-- Reconstructing from the extracted entries recovers every graph. -/
theorem entries_coefficients (G : Raw R) : entries G.coefficients = G :=
  entries.apply_symm_apply G

/-- Preservation yields exactly the two scalar equations for this unrestricted record. -/
theorem equations (G : Raw R) :
    G.Preserves ↔
      G.coefficients 0 * G.coefficients 2 + G.coefficients 1 * G.coefficients 3 = 1 ∧
      G.coefficients 0 * G.coefficients 4 + G.coefficients 1 * G.coefficients 5 = 0 := by
  rw [preserves_iff, ← ledger_admissible_iff, coefficients, ledgerRawOfCoefficients_extract]

/-- All three extracted matrices have their displayed entries, with no normalization
or choice of a preferred splitting. -/
theorem matrices (G : Raw R) :
    extractMatrix G.p.natural = (fun _ k => ![G.coefficients 0, G.coefficients 1] k.down) ∧
    extractMatrix G.i.natural = (fun k _ => ![G.coefficients 2, G.coefficients 3] k.down) ∧
    extractMatrix G.j.natural = (fun k _ => ![G.coefficients 4, G.coefficients 5] k.down) := by
  have h : ledgerRawOfCoefficients G.coefficients = G.data :=
    ledgerRawOfCoefficients_extract _
  constructor
  · change extractMatrix G.data.p = _
    rw [← h]
    exact extractMatrix_evaluateMatrix _
  constructor
  · change extractMatrix G.data.i = _
    rw [← h]
    exact extractMatrix_evaluateMatrix _
  · change extractMatrix G.data.j = _
    rw [← h]
    exact extractMatrix_evaluateMatrix _

/-- Restricting coefficients to a new ring rebuilds the ledger over the new test algebras. -/
def change (G : Raw R) (φ : R →+* S) : Raw S :=
  read ⟨G.p.change φ |>.natural, G.i.change φ |>.natural, G.j.change φ |>.natural⟩

/-- Reassembling after coefficient change restricts all three original natural
families, including the two independent increment directions. -/
theorem data_change (G : Raw R) (φ : R →+* S) :
    (G.change φ).data =
      ⟨((LinearGraph.read G.data.p).change φ).natural,
        ((LinearGraph.read G.data.i).change φ).natural,
        ((LinearGraph.read G.data.j).change φ).natural⟩ := by
  rw [change, data_read]
  simp only [data, LinearGraph.read_natural]

/-- The six extractions commute with every coefficient homomorphism. -/
theorem coefficients_change (G : Raw R) (φ : R →+* S) :
    (G.change φ).coefficients = φ ∘ G.coefficients := by
  rw [coefficients, data_change]
  simp only [data, LinearGraph.read_natural]
  funext k
  fin_cases k
  · exact G.p.matrix_change φ ⟨0⟩ ⟨0⟩
  · exact G.p.matrix_change φ ⟨0⟩ ⟨1⟩
  · exact G.i.matrix_change φ ⟨0⟩ ⟨0⟩
  · exact G.i.matrix_change φ ⟨1⟩ ⟨0⟩
  · exact G.j.matrix_change φ ⟨0⟩ ⟨0⟩
  · exact G.j.matrix_change φ ⟨1⟩ ⟨0⟩

end Raw

variable {R : Type u} [CommRing R]

/-- A primitive ledger record satisfying the original preservation tests. -/
abbrev Record (R : Type u) [CommRing R] := {G : Raw R // G.Preserves}

/-- This equivalence uses the independently defined families of Part 3 at both endpoints. -/
def records : LedgerLinearData R ≃ Record R :=
  Raw.equiv.subtypeEquiv (fun d => by
    change d.Admissible ↔ (Raw.read d).Preserves
    rw [Raw.preserves_iff, Raw.data_read])

/-- Example 22.6(1). The objects are all and only the six-entry solutions. -/
def solutions : LedgerCoefficients R ≃ Record R := ledgerLinearEquiv.trans records

/-- Extracting the entries of any solution reads their actual values from its graphs. -/
theorem solutions_entries (G : Record R) :
    (solutions.symm G).val = G.val.coefficients := rfl

/-- The same graph reads both the generic linear polynomial and its standard basis entries.
This applies to `p`, `i`, `j` and to every comparison of the two ledgers. -/
theorem generic_basis {ι κ : Type u} [Fintype ι] [DecidableEq ι]
    (G : LinearGraph R ι κ) (A : CommAlgCat.{u} R) (s : κ) (t : ι) :
    G.graph.polynomial s = ∑ j, MvPolynomial.C (extractMatrix G.natural s j) *
        MvPolynomial.X j ∧
    G.graph.app A (Pi.single t 1) s = algebraMap R A (extractMatrix G.natural s t) :=
  ⟨G.polynomial_eq s, (matrix_basis G.natural A t s).symm⟩

end

end SHIGURE.Reconstruction.SplitLedger
