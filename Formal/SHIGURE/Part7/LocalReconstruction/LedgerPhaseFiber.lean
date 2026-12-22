import Formal.SHIGURE.Part7.LocalReconstruction.LedgerPhase
import Formal.SHIGURE.Part3.ConstrainedChanges.PhaseLedgerSingleLedgerCoefficientFamily

/-! # Busy records over the fixed atomic ledger

## Implementation notes

The target of Example 8.15 is the single ledger in Construction 8.8. The
actual two chosen identifications are retained in that fiber. The evaluation
identification supplies the unit tests. We prove the reading functor an
equivalence by precomposing with the established equivalences of Part 3.
This keeps the original arrows and coefficient maps.
-/

universe u

namespace SHIGURE.Reconstruction.Phase.FixedLedger

open CategoryTheory SemanticChanges ConstrainedChanges.PhaseLedger
open scoped SHIGURE.ConstrainedChanges.PhaseLedger

noncomputable section

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Restriction of the record equivalence to the two unit tests. -/
def unitRecords : UnitCandidate R ≃ Evaluated R :=
  (Record.equiv R).subtypeEquiv (fun _ => Iff.rfl)

/-- Read from a conditional solution with its given evaluation identification. -/
def record (x : FinishSingleLedgerUnitFiber R) : Evaluated R := by
  let p := x.fst.fst.toCandidate R
  have h := Discrete.eq_of_hom x.iso.hom
  change (p.val.delta, p.val.mu) = x.snd.as.val at h
  refine ⟨Record.read p, ?_⟩
  change IsUnit (p.val.delta, p.val.mu).1 ∧ IsUnit (p.val.delta, p.val.mu).2
  rw [h]
  exact x.snd.as.property

/-- Discrete functor laws depend only on the target being discrete.
Keeping them polymorphic avoids reducing the two pullback compositions. -/
private def discreteReading {C : Type*} [Category* C] {B : Type*} (v : C → B)
    (h : ∀ {x y : C}, (x ⟶ y) → v x = v y) : C ⥤ Discrete B where
  obj x := Discrete.mk (v x)
  map f := Discrete.eqToHom (h f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A comparison in the unit fiber retains the whole admitted finish record. -/
private theorem record_eq {x y : FinishSingleLedgerUnitFiber R} (f : x ⟶ y) :
    record x = record y :=
  Subtype.ext (congrArg
    (fun y : FinishAdmitted R => Record.read (y.toCandidate R))
    (finishAdmitted_eq_of_hom R f.fst.fst))

/-- Read the actual homs of the fiber, whose fixed roles include the named parameters. -/
def reading (R : Type u) [CommRing R] :
    FinishSingleLedgerUnitFiber R ⥤ Discrete (Evaluated R) :=
  discreteReading record record_eq

/-- Every primitive record occurs and the original coefficient-preserving
comparisons are in bijection with those of the evaluated records. -/
theorem reading_isEquivalence (R : Type u) [CommRing R] :
    (reading R).IsEquivalence := by
  let U := finishPartIUnitMap R ⋙ forgetPartIUnitParameters R
  letI := finishPartIUnitMap_isEquivalence R
  letI := forgetPartIUnitParameters_isEquivalence R
  letI := finishUnitCandidates_isEquivalence R
  letI : U.IsEquivalence := by unfold U; infer_instance
  have h : U ⋙ reading R =
      finishUnitCandidates R ⋙ (Discrete.equivalence unitRecords).functor := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (h_map := ?_)
    intros
    exact Subsingleton.elim _ _
  letI : (U ⋙ reading R).IsEquivalence := by rw [h]; infer_instance
  exact CategoryTheory.Functor.isEquivalence_of_comp_left U (reading R)

/-- The conditional family over the original single ledger, including its comparisons. -/
def equivalence (R : Type u) [CommRing R] :
    FinishSingleLedgerUnitFiber R ≌ Discrete (Evaluated R) := by
  letI := reading_isEquivalence R
  exact (reading R).asEquivalence

/-- Record transport agrees exactly with the given fiber action on each algebra. -/
theorem record_change (φ : R →+* S) (x : FinishSingleLedgerUnitFiber R) :
    record ((finishSingleLedgerUnitBaseChange R φ).obj x) = (record x).change φ := by
  apply Subtype.ext
  change Record.read (((finishSingleLedgerUnitBaseChange R φ).obj x).fst.fst.toCandidate S) =
    Record.read (Candidate.map R φ (x.fst.fst.toCandidate R))
  rw [finishSingleLedgerUnitBaseChange_record]
  exact congrArg Record.read (Subtype.ext rfl)

/-- The localized coordinate ring of Example 8.15 represents all evaluated tables. -/
def points (k : Type u) [CommRing k] (R : Type u) [CommRing R] [Algebra k R] :
    (UnitCandidateRing k →ₐ[k] R) ≃ Evaluated R :=
  (finishUnitPointEquiv R k).trans unitRecords

/-- Reading the genuine fixed-target solution of a localized point returns its table. -/
theorem point_record (k : Type u) [CommRing k] [Algebra k R]
    (q : UnitCandidateRing k →ₐ[k] R) :
    record (finishSingleLedgerUnitPoint R k q) = points k R q := rfl

/-- Naturality of the point correspondence, including operations and Busy memberships. -/
theorem points_change {k : Type u} [CommRing k] [Algebra k R] [Algebra k S]
    (φ : R →ₐ[k] S) (q : UnitCandidateRing k →ₐ[k] R) :
    points k S (φ.comp q) = (points k R q).change φ.toRingHom := by
  rw [← point_record, ← point_record, ← record_change]
  exact Discrete.eq_of_hom ((reading S).map (finishSingleLedgerUnitPoint_natural R k φ q).hom)

end

end SHIGURE.Reconstruction.Phase.FixedLedger
