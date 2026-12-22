import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRunExamples
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRealization
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationTransport

/-! # Direct tests on endpoint candidates and their comparisons (§23.1)

The first search has one sort and a directed relation test. The second
has two sorts with indistinguishable state maps and two different type
comparisons. The final square has a single type and two state maps.

## Implementation notes

The tests in Theorem 23.2 compare both the theory and state maps. Splitting the trials
between a singleton state space with two sorts and a two-element state space with one
sort prevents one failed comparison from concealing the other.
-/

namespace SHIGURE.FiniteDetermination.Search.PredicateExamples

open CategoryTheory Labeling Examples Executions

/-- The same singleton function in either direction between two relation tables. -/
def raw (r s : Bool) : step.Raw :=
  ⟨⟨()⟩, (OnePoint.point r false).val, (OnePoint.point s false).val, fun _ _ => ()⟩

/-- The domain and both Laws pass in either direction. Only the relation obstructs reversal. -/
theorem step_test : step.valid (raw false true) ∧ ¬ step.valid (raw true false) := by
  rw [← step.scan.correct, ← step.scan.correct]
  exact ⟨rfl, fun e => List.cons_ne_nil Check.relation [] e⟩

/-- A scan accepting the forbidden reversal cannot supply a correctness certificate. -/
theorem scan_test :
    Nonempty (Scan step.valid) ∧
      ¬ ∃ s : Scan step.valid, s.failures (raw true false) = [] := by
  refine ⟨⟨step.scan⟩, ?_⟩
  rintro ⟨s,h⟩
  exact step_test.2 ((s.correct _).mp h)

/-- In a certified witness procedure the expression used for the test must agree
with its prescribed condition, including at a rejected correspondence. -/
theorem procedure_test :
    (Procedure.selected false true).test Bool.not = true ∧
      ¬ ∃ p : Procedure (Bool → Bool),
        p.condition = (Procedure.selected false true).condition ∧ p.test id = true := by
  refine ⟨rfl, ?_⟩
  rintro ⟨p, e, h⟩
  have v := (p.correct id).mp h
  rw [e] at v
  exact Bool.false_ne_true v

/-- The very same endpoint and witness are checked against both requested values. -/
theorem restriction_test :
    (filters targetBit true).objects.valid (accepted false).data ∧
      ¬ (filters targetBit false).objects.valid (accepted false).data :=
  ⟨(accepted false).valid, fun h => Bool.false_ne_true h.2⟩

/-- Both correspondences are bijections, only the identity preserves the chosen witness. -/
theorem witness_test :
    ((filters targetBit true).compare (accepted false).data (accepted false).data).valid
      (𝟙 _, 𝟙 _) ∧
      ¬ ((filters targetBit true).compare (accepted false).data (accepted false).data).valid
        (𝟙 _, exchange) :=
  ⟨(filters targetBit true).refl (accepted false).valid, fun h => Bool.false_ne_true h.2.2.symm⟩

namespace Permutation

open SortSwap

/-- The equal-sort change type permits simultaneous exchange at its two endpoints. -/
def changes : Steps labels Name where
  src := 𝟭 _
  tgt := 𝟭 _
  word _ := Interpretation.identity theory
  square f := (Category.comp_id (labels.theoryIso f).hom).trans
    (Category.id_comp (labels.theoryIso f).hom).symm

/-- The identity interpretation on the two singleton sorts is a genuine change. -/
def x : changes.Solution :=
  let r : changes.Raw := ⟨.star, node.value.val, node.value.val, fun _ a => a⟩
  ⟨r, (changes.scan.correct r).mp rfl⟩

/-- Keep both endpoint components fixed and change just the prescribed correspondence. -/
def pair (b : Bool) : x.Pair x := (b, Node.identity node, Node.identity node)

/-- Two state identities cannot cover a declared exchange of the endpoint sorts. -/
theorem type_test :
    Steps.Solution.typed (pair false) ∧ ¬ Steps.Solution.typed (pair true) :=
  ⟨⟨rfl, rfl⟩, fun h => Bool.false_ne_true h.1⟩

/-- This is also a difference of actual squares over the quotient theory category. -/
theorem covers_test :
    x.covers x false (Iso.refl (Arrow.mk x.hom)) ∧
      ¬ x.covers x true (Iso.refl (Arrow.mk x.hom)) := by
  refine ⟨⟨(labels.word_id .star).symm, (labels.word_id .star).symm⟩, fun h => ?_⟩
  exact Bool.false_ne_true (perm_injective ((labels.word_id .star).trans h.1))

/-- A fixed identification checks the type comparison even on singleton states. -/
theorem conditional_test :
    fixed.fixed fixed (Node.identity node) ∧ ¬ fixed.fixed fixed swap :=
  ⟨((fixed.inspect fixed eqTest).correct _).mp fixed_identity, no_fixed_swap⟩

/-- No correct equality procedure can identify these two interpretation classes. -/
theorem equality_test :
    eqTest.test (i := .star) (j := .star) true true = true ∧
      ¬ ∃ t : TheoryEquality labels, t.test (i := .star) (j := .star) false true = true := by
  refine ⟨rfl, ?_⟩
  rintro ⟨t, h⟩
  exact Bool.false_ne_true (perm_injective ((t.correct .star .star false true).mp h))

end Permutation

/-- The same primitives on two states leave all functions free. -/
def actions : Steps pairLabels (Discrete Unit) where
  src := 𝟭 _
  tgt := 𝟭 _
  word _ := Interpretation.identity OnePoint.theory
  square _ := rfl

/-- With empty relation and domain each function defines an admissible change. -/
def action (f : Bool → Bool) : actions.Solution :=
  let r : actions.Raw := ⟨⟨()⟩, (pairRaw f).world root, (pairRaw f).world root, fun _ => f⟩
  ⟨r, (actions.scan.correct r).mp rfl⟩

/-- The proposed square uses identity comparisons at the two endpoints. -/
def unchanged (f : Bool → Bool) : (action id).Pair (action f) :=
  (𝟙 _, Node.identity (action id).source, Node.identity (action id).target)

/-- The state equation can fail when both projected theory components agree. -/
theorem square_test :
    Steps.Solution.commutes (unchanged id) ∧
      Steps.Solution.typed (unchanged Bool.not) ∧
      ¬ Steps.Solution.commutes (unchanged Bool.not) := by
  have t (f : Bool → Bool) : Steps.Solution.typed (unchanged f) := ⟨rfl,rfl⟩
  rw [← Steps.Solution.states_iff _ (t id), ← Steps.Solution.states_iff _ (t Bool.not)]
  exact ⟨rfl, t _, Bool.false_ne_true⟩

/-- A genuine simultaneous renaming of states and of the selected slot value. -/
def rename : Alias (OnePoint.frame Bool) (OnePoint.frame Bool) where
  sort _ := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  fixed := rfl
  slots := ⟨fun z i => !(z i), fun z i => !(z i),
    fun _ => funext fun _ => Bool.not_not _, fun _ => funext fun _ => Bool.not_not _⟩

/-- A change in the designated set of sorts is a different problem, even on the same carrier. -/
def other : Observation.Frame OnePoint.sig := { OnePoint.frame Bool with fixed := Set.univ }

/-- Aliasing acts on all named values and cannot change which sorts are designated. -/
theorem alias_test :
    (rename.move (OnePoint.marked false).val).slot () = true ∧
      ¬ Nonempty (Alias (OnePoint.frame Bool) other) := by
  refine ⟨rfl, ?_⟩
  rintro ⟨e⟩
  have h : () ∈ other.fixed := trivial
  rw [← e.fixed] at h
  exact h

end SHIGURE.FiniteDetermination.Search.PredicateExamples
