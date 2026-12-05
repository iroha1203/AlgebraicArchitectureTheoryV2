import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPrimitiveLawEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.ClosedFixedTheoryNonliteralExamples

/-! # Actual generated Laws for a nonliteral fixed replacement

The fixed zero is translated to a strict let of zero. The independent source
has both constants false, while the independent target has zero=false and
one=true. Both generated total Laws hold. Keeping the original source one=true
instead makes its own generated Law fail for the same nonliteral arrow.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedNonliteralLawExamples

open CategoryTheory LiteralMixed

/-- The existing closed fixed theory used to test a nonliteral interpretation. -/
private abbrev P := ClosedFixedTheoryBasicExamples.fixedTheory
/-- The prescribed fixed Bool structure retained by the nonliteral examples. -/
private abbrev D := NameOnlyBasicExamples.fixedData
/-- The independent source model with the changed nonfixed total value. -/
private abbrev A := ClosedFixedTheoryBasicExamples.changedModel
/-- The independent target model with the original total values. -/
private abbrev B := ClosedFixedTheoryBasicExamples.originalModel

/-- The original quotient arrow has an actual strict-let fixed replacement. -/
def arrow : P ⟶ P := ClosedFixedTheoryNonliteralExamples.modified false

/-- The chosen actual representative retains the strict-let operation AST. -/
def interpretation : Interpretation P.theory P.theory :=
  ClosedFixedTheoryNonliteralExamples.modifiedInterpretation false

/-- The nonliteral representative is exactly the original quotient arrow. -/
theorem interpretation_eq :
    Theory.ofInterpretation interpretation = ClosedFixedTheory.Hom.theoryHom arrow := rfl

/-- Every original sort is fixed, so the independent raw variable-map family is empty. -/
def rawH (source : P.fixedModels D) : VariableMaps arrow D source B :=
  fun s => False.elim (s.property ⟨s.val, rfl⟩)

/-- Assemble independently specified endpoints before imposing any generated Law. -/
def mixed (source : P.fixedModels D) : Structure (signature P P arrow) :=
  assembleStructure arrow D source B (rawH source)

/-- The actual Construction 7.5 Law uses the original nonliteral translation. -/
def generatedLaw (n : Bool) : Law (signature P P arrow) :=
  preservationLawFor arrow interpretation interpretation_eq (.total n)

/-- The fixed operation replacement really differs from the named operation AST. -/
theorem fixed_zero_not_literal :
    interpretation.translation.operation (.total false) ≠
      (ClosedFixedTheoryBasicExamples.ambientNames false).toTranslation.operation (.total false) :=
  ClosedFixedTheoryNonliteralExamples.fixed_zero_not_literal false

/-- Completion on the changed independent source is the identity on its fixed Bool carrier. -/
theorem changed_completion :
    completeHFor arrow D A B (rawH A) interpretation interpretation_eq =
      (fun _ x => x) := by
  funext s x
  change completeMaps arrow D A B (rawH A) s x = x
  erw [completeMaps_fixed arrow D A B (rawH A) s x]
  rfl

/-- Completion on the original independent source is also the fixed identity. -/
theorem original_completion :
    completeHFor arrow D B B (rawH B) interpretation interpretation_eq =
      (fun _ x => x) := by
  funext s x
  change completeMaps arrow D B B (rawH B) s x = x
  erw [completeMaps_fixed arrow D B B (rawH B) s x]
  rfl

/-- Each named replacement selects the independently interpreted target zero. -/
theorem named_replacement_evaluates (n : Bool) :
    ((ClosedFixedTheoryBasicExamples.ambientNames false).toTranslation.operation (.total n)).Evaluates
      B.model.obj Assignment.empty false := by
  have read := namedOperation_evaluates_iff
    (ClosedFixedTheoryBasicExamples.ambientNames false) B.model (.total n)
    Assignment.empty false
  rw [Assignment.eq_empty (Assignment.mapSorts (X := B.model.obj.carrier)
    (ClosedFixedTheoryBasicExamples.ambientNames false).onSort Assignment.empty)] at read
  apply read.mpr
  apply (((ClosedFixedTheoryBasicExamples.ambientNames false).restrict B.model.obj).graph_total_iff n _ _).mpr
  cases n <;> rfl

/-- The strict-let fixed zero and the translated ambient one both evaluate to target zero. -/
theorem replacement_evaluates (n : Bool) :
    (interpretation.translation.operation (.total n)).Evaluates B.model.obj Assignment.empty false := by
  cases n with
  | false =>
    change (Term.letBind
      ((ClosedFixedTheoryBasicExamples.ambientNames false).toTranslation.operation (.total false))
      (.var .here)).Evaluates B.model.obj Assignment.empty false
    apply (Term.evaluates_let_iff _ _ _ _ _).mpr
    exact ⟨false, named_replacement_evaluates false,
      (Term.evaluates_var_iff _ _ _ _).mpr rfl⟩
  | true => exact named_replacement_evaluates true

/-- Both original total operations satisfy their actual generated Laws with the nonliteral representative. -/
theorem totalLaw_positive (n : Bool) : (generatedLaw n).Holds (mixed A) := by
  apply (totalLaw_holds_iff arrow D A B (rawH A) interpretation interpretation_eq n).mpr
  intro xs
  have empty : xs = Assignment.empty := Assignment.eq_empty xs
  subst xs
  rw [ClosedFixedTheoryBasicExamples.changedModel_total]
  erw [changed_completion]
  have inputs :
      Assignment.mapSorts (X := B.model.obj.carrier) interpretation.onSort
        ((Assignment.empty (X := A.model.obj.carrier)).map (fun (_ : Unit) (x : Bool) => x)) =
        Assignment.empty := Assignment.eq_empty _
  erw [inputs]
  exact replacement_evaluates n

/-- Changing only the independent source one refutes its actual generated Law. -/
theorem original_one_rejects_law : ¬ (generatedLaw true).Holds (mixed B) := by
  intro holds
  have condition := (totalLaw_holds_iff arrow D B B (rawH B) interpretation interpretation_eq true).mp holds
  have bad := condition Assignment.empty
  rw [ClosedFixedTheoryBasicExamples.originalModel_one] at bad
  erw [original_completion] at bad
  have inputs :
      Assignment.mapSorts (X := B.model.obj.carrier) interpretation.onSort
        ((Assignment.empty (X := B.model.obj.carrier)).map (fun (_ : Unit) (x : Bool) => x)) =
        Assignment.empty := Assignment.eq_empty _
  erw [inputs] at bad
  have impossible := Term.evaluates_unique B.model.obj
    (interpretation.translation.operation (.total true)) Assignment.empty
    (replacement_evaluates true) bad
  exact Bool.noConfusion impossible

end SHIGURE.SemanticChanges.LiteralMixedNonliteralLawExamples
