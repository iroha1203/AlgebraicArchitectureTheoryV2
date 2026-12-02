import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidates
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Execution of fixed-row ledger candidates

Example 8.7 obtains preservation of every operation word from Example 7.3.

## Implementation notes

The split system uses paired states so its executions can be compared directly
to `Ledger.split`. A system on coordinate functions would require transporting
whole-word values. The mathlib equivalences transport the three evaluated linear
maps at the point where they enter the ledger operations.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory
open SHIGURE.SemanticChanges

namespace LedgerData

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Example 8.7's split read is the evaluated projection in paired coordinates. -/
def read (A : LedgerData R) (x : S × S) : S :=
  Equiv.funUnique (Fin 1) S (A.projection.run ((finTwoArrowEquiv S).symm x))

/-- Example 8.7's `apply` adds the evaluated inclusion of its parameter. -/
def applyIncrement (A : LedgerData R) (amount : S) : S × S :=
  finTwoArrowEquiv S (A.inclusion.run ((Equiv.funUnique (Fin 1) S).symm amount))

/-- Example 8.7's `compact` adds the evaluated compaction of its parameter. -/
def compactIncrement (A : LedgerData R) (offset : S) : S × S :=
  finTwoArrowEquiv S (A.compaction.run ((Equiv.funUnique (Fin 1) S).symm offset))

/-- The two updates from Example 8.7 use the same named edges as Example 7.3. -/
def split (A : LedgerData R) (S : Type u) [CommRing S] [Algebra R S] :
    @PartialSystem (Ledger.SplitSort S) (Ledger.splitQuiver S) where
  State _ := S × S
  step e x := Part.some (x + match e with
    | .apply amount => A.applyIncrement amount
    | .compact offset => A.compactIncrement offset)

end LedgerData

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Specialize the unique fixed-row parameters to their values in the input array. -/
private theorem fixedLedger_normalForm (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1) :
    a.val = fixedLedgerCoefficients R (a.val 2) (a.val 4) := by
  obtain ⟨p, hp, _⟩ := (fixed_ledger_coefficients_iff R a).mp h
  have hlam : a.val 2 = p.1 := congrFun hp 2
  have hmu : a.val 4 = p.2 := congrFun hp 4
  rw [hlam, hmu]
  exact hp

/-- In the fixed basis, the evaluated projection agrees with the read of
Example 7.3 and with its state projection to the atomic ledger. -/
theorem fixedLedger_read (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1) (x : S × S) :
    (ledgerEvaluation R a).val.read x = Ledger.splitRead S x := by
  change (ledgerDataOfCoefficients R a.val).projection.run ![x.1, x.2] 0 = x.1 + x.2
  rw [fixedLedger_normalForm a h]
  simp [ledgerDataOfCoefficients, fixedLedgerCoefficients, NaturalLinearMap.ofMatrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- In the fixed basis, the evaluated inclusion gives the increment of the
`apply` step in Example 7.3. -/
theorem fixedLedger_apply_increment (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1) (amount : S) :
    (ledgerEvaluation R a).val.applyIncrement amount =
      (algebraMap R S (a.val 2) * amount, (1 - algebraMap R S (a.val 2)) * amount) := by
  change
    ((ledgerDataOfCoefficients R a.val).inclusion.run (fun _ => amount) 0,
      (ledgerDataOfCoefficients R a.val).inclusion.run (fun _ => amount) 1) = _
  rw [fixedLedger_normalForm a h]
  simp [ledgerDataOfCoefficients, fixedLedgerCoefficients, NaturalLinearMap.ofMatrix,
    Matrix.mulVec, dotProduct]

/-- In the fixed basis, the evaluated compaction gives the increment of the
`compact` step in Example 7.3. -/
theorem fixedLedger_compact_increment (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1) (offset : S) :
    (ledgerEvaluation R a).val.compactIncrement offset =
      (algebraMap R S (a.val 4) * offset, -(algebraMap R S (a.val 4) * offset)) := by
  change
    ((ledgerDataOfCoefficients R a.val).compaction.run (fun _ => offset) 0,
      (ledgerDataOfCoefficients R a.val).compaction.run (fun _ => offset) 1) = _
  rw [fixedLedger_normalForm a h]
  simp [ledgerDataOfCoefficients, fixedLedgerCoefficients, NaturalLinearMap.ofMatrix,
    Matrix.mulVec, dotProduct, neg_mul]

/-- The inclusion and compaction identifications agree with the two actual
generator steps of Example 7.3. -/
private theorem fixedLedger_step_eq_split (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1) {s t : Ledger.SplitSort S}
    (e : @Quiver.Hom _ (Ledger.splitQuiver S) s t) (x : S × S) :
    ((ledgerEvaluation R a).val.split S).step e x =
      (Ledger.split S (algebraMap R S (a.val 2)) (algebraMap R S (a.val 4))).step e x := by
  cases e with
  | apply amount =>
    change Part.some (x + (ledgerEvaluation R a).val.applyIncrement amount) = _
    rewrite [fixedLedger_apply_increment a h]
    rfl
  | compact offset =>
    change Part.some (x + (ledgerEvaluation R a).val.compactIncrement offset) =
      Part.some (x.1 + algebraMap R S (a.val 4) * offset,
        x.2 - algebraMap R S (a.val 4) * offset)
    rewrite [fixedLedger_compact_increment a h, sub_eq_add_neg]
    rfl

/-- On every word, executing the evaluated fixed-row candidate gives the same
split state as Example 7.3 with its evaluated parameters. -/
theorem fixedLedger_run_eq_split (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1) {s t : Ledger.SplitSort S}
    (w : @Quiver.Path _ (Ledger.splitQuiver S) s t) (x : S × S) :
    ((ledgerEvaluation R a).val.split S).run w x =
      (Ledger.split S (algebraMap R S (a.val 2)) (algebraMap R S (a.val 4))).run w x := by
  induction w with
  | nil => rfl
  | cons w e ih =>
    simp only [PartialSystem.run_cons, ih]
    apply congrArg (((Ledger.split S (algebraMap R S (a.val 2))
      (algebraMap R S (a.val 4))).run w x).bind)
    funext y
    exact fixedLedger_step_eq_split a h e y

/-- Each step of Example 7.3 returns `Part.some`, and the word domain
follows by induction from the domains of its prefix and final step. -/
private theorem ledger_split_run_dom (lam mu : S) {s t : Ledger.SplitSort S}
    (w : @Quiver.Path _ (Ledger.splitQuiver S) s t) (x : S × S) :
    ((Ledger.split S lam mu).run w x).Dom := by
  induction w with
  | nil => exact Part.some_dom x
  | cons w e ih => exact ⟨ih, True.intro⟩

/-- The evaluated fixed-row candidate is defined on every word and input. -/
theorem fixedLedger_run_dom (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1) {s t : Ledger.SplitSort S}
    (w : @Quiver.Path _ (Ledger.splitQuiver S) s t) (x : S × S) :
    (((ledgerEvaluation R a).val.split S).run w x).Dom := by
  rw [fixedLedger_run_eq_split a h]
  exact ledger_split_run_dom _ _ w x

/-- Example 8.7: the read of the evaluated fixed-row candidate on any word
agrees with the atomic read after the translation of Example 7.3. The source
domain is total, and forward simulation supplies the translated domain. -/
theorem fixedLedger_word (a : LedgerCandidate R)
    (h : a.val 0 = 1 ∧ a.val 1 = 1)
    (w : @Quiver.Path (Ledger.SplitSort S) (Ledger.splitQuiver S)
      Ledger.SplitSort.state Ledger.SplitSort.state) (x : S × S) :
    Part.map ((ledgerEvaluation R a).val.read (S := S))
        (((ledgerEvaluation R a).val.split S).run w x) =
      Part.map (α := S) (Ledger.atomicRead S)
        ((Ledger.atomic S).run ((Ledger.translation S).word w)
          ((ledgerEvaluation R a).val.read (S := S) x)) := by
  have hread : (ledgerEvaluation R a).val.read (S := S) = Ledger.splitRead S :=
    funext (fixedLedger_read (S := S) a h)
  rw [fixedLedger_run_eq_split a h, hread]
  let lam := algebraMap R S (a.val 2)
  let mu := algebraMap R S (a.val 4)
  have hx := ledger_split_run_dom lam mu w x
  have hy := run_dom_forward (Ledger.projection S lam mu)
    (Ledger.projection_forward S lam mu) w x hx
  refine Part.ext' ⟨fun _ => hy, fun _ => hx⟩ ?_
  intro hs _
  exact Ledger.projection_word S lam mu w x hs

end SHIGURE.ConstrainedChanges.PolynomialCandidates
