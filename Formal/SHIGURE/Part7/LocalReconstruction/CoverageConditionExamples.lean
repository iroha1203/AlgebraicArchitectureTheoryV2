import Formal.SHIGURE.Part7.LocalReconstruction.CoverageConditions
import Mathlib.CategoryTheory.CodiscreteCategory

/-! # Admissibility and marked evaluations after joining the reports (§19.6)

One inconsistent input lacks an identity comparison on an accepted object.
A second one has a total functional evaluation that changes along the
unique isomorphism between two inputs.

## Implementation notes

For Setting 22.4 use discrete labels to test closure of the comparison criterion, then
add arrows between the labels to test evaluation invariance. With only identity
comparisons every proposed evaluation would be invariant.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Coverage.ConditionExamples

open CategoryTheory Relative

/-- Two independent candidates for testing reflexivity of the comparison criterion. -/
abbrev Labels := Discrete Bool

/-- The baseline criterion accepts all candidates and all available arrows. -/
def permitted : Criteria Labels where
  objects := Tables.read fun _ => True
  arrows _ _ := Tables.read fun _ => True
  refl _ := trivial
  trans _ _ _ _ _ _ _ := trivial
  symm _ _ _ _ := trivial

/-- All membership bits are specified, including the erroneous negative identities. -/
def denied : Tests Labels (Σ x y : Labels, x ⟶ y) Labels where
  objects := (Tests.split permitted).objects
  arrows x y i f p := i = ⟨x,y,f⟩ ∧ False = p

/-- A missing identity comparison already contradicts the joined groupoid tests. -/
theorem test_validity : (Tests.split permitted).Valid ∧ ¬ denied.Valid := by
  refine ⟨Tests.split_valid _, fun h => ?_⟩
  have hx : Seen denied.objects ⟨false⟩ True := ⟨⟨false⟩, rfl, rfl⟩
  obtain ⟨_, _, e⟩ := h.refl hx
  exact Eq.mpr e trivial

/-- Change the set of comparisons so the two labels are now isomorphic. -/
abbrev X := Codiscrete Bool
/-- A complete evaluation reports one bit per input and proposed Boolean value. -/
abbrev Key := GraphSlot (fun _ : Unit => X) (fun _ => Bool)

/-- The positive test uses the same marked value at both names. -/
def invariant : EvaluationTables X Bool :=
  EvaluationTables.read (𝟭 X) ((Functor.const X).obj (Discrete.mk true)) {true}

/-- For the negative test retain the same allowed set and use each name as its own value. -/
def varies : Values Key Bool X Bool where
  graph := Cover.singletons (fun k : Key => k.2.1.as = k.2.2)
  membership := (Values.split invariant).membership

/-- Each singleton report equates the output with the underlying Boolean label. -/
theorem observes (x : X) (b : Bool) : varies.At x b ↔ x.as = b := by
  refine ⟨?_, fun e => ⟨⟨(),x,b⟩, rfl, propext (iff_true_intro e)⟩⟩
  rintro ⟨_, _, h⟩
  exact Eq.mpr h trivial

/-- Read both bits for one marked input. -/
theorem graph_test : varies.At ⟨false⟩ false ∧ ¬ varies.At ⟨false⟩ true :=
  ⟨(observes _ _).mpr rfl, fun h => Bool.false_ne_true ((observes _ _).mp h)⟩

/-- The failure does not come from coverage or totality. -/
theorem functional :
    Cover varies.graph ∧ Cover varies.membership ∧ GraphPresentation.IsTotal varies.At :=
  ⟨Cover.singleton_cover _, (Values.split_valid invariant).membership,
    fun ⦃_ _ _⦄ h k => ((observes _ _).mp h).symm.trans ((observes _ _).mp k),
    fun x => ⟨x.as, (observes _ _).mpr rfl⟩⟩

/-- The varying table fails the comparison test despite having a unique output. -/
theorem value_validity : (Values.split invariant).Valid ∧ ¬ varies.Valid := by
  refine ⟨Values.split_valid _, fun h => ?_⟩
  have a := h.invariant (show (⟨false⟩ : X) ⟶ ⟨true⟩ from ()) _ graph_test.1
  exact Ne.symm Bool.false_ne_true ((observes _ _).mp a)

/-- The membership table is separate from the evaluation graph. -/
theorem membership_test :
    Seen varies.membership true True ∧ ¬ Seen varies.membership false True := by
  have q (b : Bool) : Seen varies.membership b True ↔ b ∈ invariant.allowed := by
    change Seen (Values.split invariant).membership b True ↔ _
    rw [← (Values.split_valid invariant).allowed, Values.roundtrip]
  rw [q, q]
  exact ⟨rfl, Bool.false_ne_true⟩

end SHIGURE.Reconstruction.Coverage.ConditionExamples
