import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTranslatedObservation
import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorObservationExampleModel

/-! # The same original tensor map sees the chosen read and rejects a different one -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample

open CategoryTheory TensorRealization NativeTensorObservation

/-- Construction 7.5 observation fixture. Identity naming retains both unary reads so a choice of
observation can be tested on the same map. -/
def originalNames : Subsignature signature signature :=
  ⟨SignatureNames.identity signature, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩

/-- A second designation chooses the zero read in place of the coordinate read,
with the same source and fixed output modules. -/
def swappedNames : Subsignature signature signature :=
  ⟨{ SignatureNames.identity signature with
      onTotal := Bool.not
      totalArity := fun _ => rfl },
    Function.injective_id, (by
      intro x y h
      cases x <;> cases y <;> simp_all),
    Function.injective_id, Function.injective_id, Function.injective_id⟩

/-- Use the rational identity algebra to distinguish coordinate and zero observations for the same
change in Construction 7.5. -/
private abbrev scalars := CommAlgCat.of ℚ ℚ
/-- Fix the identity translation of Setup 7.1 while varying only the designation of the target
observation. -/
private abbrev identityProgram := Interpretation.identity theory

/-- Matching names on both sides give the reference interpretation for the observation equation in
Construction 7.5. -/
private abbrev originalObservationProgram :=
  sharedNameInterpretation (P := theory) (Q := theory) originalNames originalNames

/-- Swapping the two target names tests whether the identity translation in Setup 7.1 can designate
the zero read. -/
private abbrev swappedObservationProgram :=
  sharedNameInterpretation (P := theory) (Q := theory) originalNames swappedNames

/-- The exact identity law compares the original selected read names. -/
def originalComparison :
    ComparisonWitness ((identityProgram).comp (originalObservationProgram))
      (originalObservationProgram) :=
  Classical.choice (show ((identityProgram).comp (originalObservationProgram)).Equivalent
      (originalObservationProgram) from
    Quotient.exact (show ((identityProgram).comp (originalObservationProgram)).arrow =
        (originalObservationProgram).arrow by
      change (originalObservationProgram).arrow ≫ 𝟙 theory = _
      exact Category.comp_id _))

/-- The identity pullback law of Setup 7.1 supplies the target identification for the fixed
coordinate example. -/
private theorem originalPullback : fixedModel.val = (modelPullback identityProgram scalars).obj model :=
  (Functor.congr_obj (modelPullback_identity theory scalars) model).symm

/-- The shared value reduct identifies the output of the chosen read with the fixed module required
by Construction 7.5. -/
private def outputIdentity :
    ((fixedReduct (P := theory) originalNames scalars).obj model).carrier (signature.totalArity true).output =
      valueData.carrier () :=
  fixedObservationOutput (P := theory) (data := valueData) valueNames scalars fixedModel
    (s := false) (r := ()) rfl

/-- Use the comparison from the actual program to preserve the designated read
for every state of the same noninjective fixed change. -/
theorem actual_observation_preserved (x : Input ((fixedReduct (P := theory) originalNames scalars).obj model) true) :
    transportedRead (namedObservation_eq_of_pullback identityProgram originalNames originalNames
      originalComparison scalars originalPullback) true outputIdentity
      (fun p => (((fixedReduct (P := theory) originalNames scalars).map fixedMap.val).onSort p.1) (x p)) =
    totalRead ((fixedReduct (P := theory) originalNames scalars).obj model) true
      outputIdentity x :=
  translatedNamedObservation_map identityProgram originalNames originalNames originalComparison
    valueNames scalars originalPullback fixedMap true (r := ()) rfl x

/-- Use vanishing on all inputs to compare the original and swapped reducts for Construction 7.5. -/
private def ZeroRead (M : TensorStructure ℚ signature) : Prop :=
  ∀ x : Input M true, M.total true x = 0

/-- The swapped reduct selects the zero operation, providing the vanishing side of the designation
test in Construction 7.5. -/
private theorem swapped_read_zero : ZeroRead ((fixedReduct (P := theory) swappedNames scalars).obj model) := by
  change ZeroRead (structurePullback (.ofNames swappedNames.val) model.obj)
  rw [structurePullback_ofNames]
  intro x
  rw [TensorStructure.restrict_total_apply]
  rfl

/-- At the rational state (1, 0) the chosen read returns one, excluding the swapped designation in
Construction 7.5. -/
private theorem original_read_nonzero : ¬ ZeroRead ((fixedReduct (P := theory) originalNames scalars).obj model) := by
  change ¬ ZeroRead (structurePullback (.ofNames originalNames.val) model.obj)
  rw [structurePullback_ofNames]
  intro zero
  let x : Input (model.obj.restrict originalNames.val) true := fun ⟨s, i⟩ =>
    match s, i with
    | _, .here => ((1, 0) : ℚ × ℚ)
    | _, .there j => nomatch j
  have h := zero x
  rw [TensorStructure.restrict_total_apply] at h
  exact one_ne_zero (show (1 : ℚ) = 0 from h)

/-- The native state change remains legal, but the alternate target designation
cannot be the evaluation of the original identity translation. -/
theorem swapped_designation_rejected :
    ¬ Nonempty (ComparisonWitness
      ((identityProgram).comp (originalObservationProgram))
      (swappedObservationProgram)) := by
  rintro ⟨bad⟩
  have e := namedObservation_eq_of_pullback identityProgram originalNames swappedNames bad scalars
    originalPullback
  exact original_read_nonzero (e.symm ▸ swapped_read_zero)

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample
