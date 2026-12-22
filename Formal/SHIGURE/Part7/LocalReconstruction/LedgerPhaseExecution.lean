import Formal.SHIGURE.Part7.LocalReconstruction.LedgerPhaseFiber
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerSingleLedgerOperations

/-! # The original phase protocol on the recovered graph

## Implementation notes

In Example 22.6(1) the reconstructed graph on the Busy subtype must
describe the actual finish symbol of the fixed-target protocol. Each typed
word is interpreted in its original execution category, and the recovered
single-ledger observation uses the very same translation of the word.
-/

universe u

namespace SHIGURE.Reconstruction.Phase.FixedLedger

open CategoryTheory SemanticChanges ConstrainedChanges.PhaseLedger
open scoped SHIGURE.ConstrainedChanges.PhaseLedger

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Finish on the actual Busy subtype is read by the recovered restriction
of the primitive graph, at exactly the original three coordinates. -/
def graphFinish (x : FinishSingleLedgerUnitFiber R)
    (z : Busy R (x.fst.fst.toCandidate R).val) : Idle R :=
  let W := record x
  let A := CommAlgCat.of R R
  pair (W.val.stop.app A ((W.coordinates A).symm
    (vec3 z.val.1 z.val.2.1 z.val.2.2))).val

/-- The graph output equals the actual protocol symbol, after fixing the single ledger. -/
theorem graphFinish_eq (x : FinishSingleLedgerUnitFiber R)
    (z : Busy R (x.fst.fst.toCandidate R).val) :
    graphFinish x z = Protocol.symbolValue
      (singleLedgerSourceModel R (x.fst.fst.toCandidate R)).model.obj
      (.step (singleLedgerFinishArrow R)) z :=
  ((record x).stop (CommAlgCat.of R R) (vec3 z.val.1 z.val.2.1 z.val.2.2)).trans
    ((finishSingleLedgerUnit_repaired R x).2.2.1 z).symm

/-- The same finish test commutes with the actual transport of Busy states. -/
theorem graphFinish_change (φ : R →+* S) (x : FinishSingleLedgerUnitFiber R)
    (z : Busy R (x.fst.fst.toCandidate R).val) :
    graphFinish ((finishSingleLedgerUnitBaseChange R φ).obj x)
        (finishSingleLedgerBusyBaseChange R φ x z) =
      (φ (graphFinish x z).1, φ (graphFinish x z).2) := by
  rw [graphFinish_eq, graphFinish_eq, finishSingleLedgerBusyBaseChange_finish]

/-- The idle update at unit input and finish at unit snapshot separately
measure the two unit parameters. The second input is an actual Busy point. -/
def trials (W : Evaluated R) : R × R :=
  let A := CommAlgCat.of R R
  (W.val.raw.idle.app R (vec3 0 0 1) 1,
    (pair (W.val.stop.app A ((W.coordinates A).symm (vec3 0 0 1))).val).1)

/-- No coefficient labels are read in the two graph queries. -/
theorem trials_eq (W : Evaluated R) :
    trials W = (W.val.raw.slots.value 0, W.val.raw.slots.value 1) := by
  apply Prod.ext
  · change (pair (W.val.raw.idle.app R (vec3 0 0 1))).2 = _
    rw [W.val.raw.idle_eq, idleUpdate_apply]
    change (0 : R) + W.val.raw.slots.value 0 * 1 = _
    simp
  · have h := congrArg Prod.fst (W.stop (CommAlgCat.of R R) (vec3 0 0 1))
    change (trials W).2 = _
    exact h.trans (by
      change (0 : R) + W.val.raw.slots.value 1 * 1 = _
      simp)

/-- On the unit locus these two primitive queries determine every graph and
membership test, including the third named parameter. -/
theorem trials_injective : Function.Injective (trials (R := R)) := by
  intro W V e
  rw [trials_eq, trials_eq] at e
  exact Evaluated.units.symm.injective
    (Prod.ext (Units.ext (congrArg Prod.fst e)) (Units.ext (congrArg Prod.snd e)))

/-- The query answer agrees with the actual target evaluation witness in (8.8). -/
theorem trials_record (x : FinishSingleLedgerUnitFiber R) :
    trials (record x) = x.snd.as.val := by
  rw [trials_eq]
  exact Discrete.eq_of_hom x.iso.hom

/-- Outside the two-unit locus even the whole Busy membership and ambient
finish tables can forget the interpolation parameter. -/
theorem unnamed [Nontrivial R] (δ : R) :
    ∃ W V : Record R, W ≠ V ∧ W.raw.membership = V.raw.membership ∧ W.raw.stop = V.raw.stop := by
  let c (t : R) : Candidate R := ⟨⟨δ, 0, t⟩, (closed_all_words_iff R _).mpr
    (by simp only [zero_mul])⟩
  have valid (A : CommAlgCat.{u} R) (x : Fin 3 → A) (t : R) :
      law A (Parameters.map R (algebraMap R A) ⟨δ, 0, t⟩) (triple x) = 0 := by
    change algebraMap R A 0 * (1 - algebraMap R A t) * (x 2 - x 1) = 0
    rw [map_zero, zero_mul, zero_mul]
  refine ⟨Record.read (c 0), Record.read (c 1), ?_, ?_, ?_⟩
  · intro h
    exact named_parameters_distinct R δ (congrArg (fun w => w.assemble.val) h)
  · apply Tables.ext
    rintro ⟨A, x⟩
    apply propext
    change law A (Parameters.map R (algebraMap R A) ⟨δ, 0, 0⟩) (triple x) =
        0 ↔ law A (Parameters.map R (algebraMap R A) ⟨δ, 0, 1⟩) (triple x) = 0
    exact iff_of_true (valid A x 0) (valid A x 1)
  · change release ⟨δ, 0, 0⟩ = release ⟨δ, 0, 1⟩
    apply Polynomial.Graph.ext
    intro A x
    exact release_on_old δ 0 A
      ⟨x, (holds_state_iff (oldParameters R δ 0) x).mpr (valid A x 0)⟩

/-- The graph record implies execution and observation of every typed word
in the original single-ledger protocol. -/
theorem words (x : FinishSingleLedgerUnitFiber R)
    {s t : ConstrainedChanges.PhaseLedger.Phase R} (w : Quiver.Path s t)
    (z : (system R (x.fst.fst.toCandidate R).val).State s) :
    let p := x.fst.fst.toCandidate R
    (show R from (projection R p.val).mapState t
      (Protocol.symbolValue (singleLedgerSourceModel R p).model.obj
        (.step (show (Paths.of (ConstrainedChanges.PhaseLedger.Phase R)).obj s ⟶
          (Paths.of (ConstrainedChanges.PhaseLedger.Phase R)).obj t from w)) z)) =
      (show R from (projection R p.val).mapState s z) +
        (show R from ((Ledger.atomic R).run ((translation R).word w) (0 : R)).get
          (atomic_run_dom R _)) := by
  intro p
  have h : AllWordsPreserved R p.val := (record x).val.assemble.property.2
  obtain ⟨hx, e⟩ := h w z
  rw [singleLedgerSource_path_apply R p w z hx]
  exact e hx

end

end SHIGURE.Reconstruction.Phase.FixedLedger
