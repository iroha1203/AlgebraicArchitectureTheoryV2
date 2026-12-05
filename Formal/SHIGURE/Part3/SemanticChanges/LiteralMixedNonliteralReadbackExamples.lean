import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedNonliteralLawExamples
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedCanonicalPreservation
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedFixedReadback
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedModelRoundtrip

/-! # Whole readback for a nonliteral fixed-zero translation

Construction 7.5 admits the actual strict-let replacement of fixed zero. Its
independent source has both constants false, whereas its independent target
has one=true. The written generated Laws supply primitive preservation and
therefore a canonical comparison fixed model. Theorem 7.6 recovers its whole
fixed endpoints, raw map family, and comparison fixed model. Replacing the
source by the original one=true model fails that same canonical theory.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples

open CategoryTheory LiteralMixed LiteralMixedNonliteralLawExamples

/-- The closed fixed theory of the existing strict-let zero replacement. -/
private abbrev P := ClosedFixedTheoryBasicExamples.fixedTheory

/-- The prescribed fixed zero structure of both independent endpoints. -/
private abbrev D := NameOnlyBasicExamples.fixedData

/-- The independently supplied source with both constants false. -/
private abbrev A := ClosedFixedTheoryBasicExamples.changedModel

/-- The independently supplied target retaining its original one=true. -/
private abbrev B := ClosedFixedTheoryBasicExamples.originalModel

/-- Construction 7.5 example: every written Law holds for the actual
strict-let representative. The total cases use the existing positive
nonliteral calculation; all other original primitive name types are empty. -/
theorem written_laws :
    (comparisonTheoryFor P P arrow interpretation interpretation_eq).Holds (mixed A) := by
  apply (comparisonTheoryFor_holds_iff arrow interpretation interpretation_eq _).mpr
  refine ⟨(assembleEndpointModel arrow D A B (rawH A)).property, ?_⟩
  intro l
  cases l with
  | total n => exact totalLaw_positive n
  | relation r => exact PEmpty.elim r
  | partialDomain p => exact PEmpty.elim p
  | partialValue p => exact PEmpty.elim p
  | quantity q => exact PEmpty.elim q

/-- The complete written comparison Laws generate primitive preservation for
the actual strict-let representative through the general Law equivalence. -/
theorem written_preserves :
    PrimitivePreserves interpretation A.model B.model
      (completeHFor arrow D A B (rawH A) interpretation interpretation_eq) :=
  (comparisonTheoryFor_holds_iff_primitivePreserves arrow D A B (rawH A)
    interpretation interpretation_eq).mp written_laws

/-- The same independent raw assembly preserves the canonical quotient
representative by the existing compatible-interpretation transport theorem. -/
theorem canonical_preserves :
    PrimitivePreserves (representative arrow) A.model B.model
      (completeH arrow D A B (rawH A)) :=
  (primitivePreserves_compatible_iff arrow D A B (rawH A)
    interpretation interpretation_eq).mp written_preserves

/-- Construction 7.5's actual canonical fixed model. Its object data are the
mixed structure and its fixed reduct; the strict-let representative is used
only to prove the canonical Laws. -/
def fixedModel : ComparisonFixedModel arrow D :=
  assembleComparisonFixedModel arrow D A B (rawH A) canonical_preserves

/-- The canonical model retains the entire independently assembled structure. -/
theorem fixedModel_obj : fixedModel.model.obj = mixed A :=
  assembleComparisonFixedModel_obj arrow D A B (rawH A) canonical_preserves

/-- Every compatible actual interpretation verifies the same whole raw
assembly, while the canonical comparison model has no representative field. -/
theorem compatible_representative_laws (i : Interpretation P.theory P.theory)
    (same : Theory.ofInterpretation i = ClosedFixedTheory.Hom.theoryHom arrow) :
    (comparisonTheoryFor P P arrow i same).Holds (mixed A) := by
  apply (comparisonTheoryFor_holds_iff_canonical arrow D A B (rawH A) i same).mpr
  exact fixedModel.model.property

/-- Theorem 7.6 reads back the entire independent source fixed model in the
nonliteral example, including its original primitive values and fixed reduct. -/
theorem read_source : readSource arrow D fixedModel = A :=
  readSource_assemble arrow D A B (rawH A) canonical_preserves

/-- The other whole fixed model is recovered independently, retaining the
target one=true rather than the source's changed value. -/
theorem read_target : readTarget arrow D fixedModel = B :=
  readTarget_assemble arrow D A B (rawH A) canonical_preserves

/-- The entire raw-map family is recovered by the general whole-family API.
All sorts in this example are fixed, so this family has no variable index. -/
theorem read_maps : HEq (readVariableMaps arrow D fixedModel) (rawH A) :=
  readVariableMaps_assemble_heq arrow D A B (rawH A) canonical_preserves

/-- Theorem 7.6 reassembles the whole canonical comparison fixed model from
its read endpoints and raw maps, including the actual canonical Law proof. -/
theorem reassemble_fixedModel : reassemble arrow D fixedModel = fixedModel :=
  reassemble_eq arrow D fixedModel

/-- The actual representative used to construct this canonical model has a
strict-let fixed-zero AST, as established by the existing nonliteral example. -/
theorem fixed_replacement_not_literal :
    interpretation.translation.operation (.total false) ≠
      (ClosedFixedTheoryBasicExamples.ambientNames false).toTranslation.operation (.total false) :=
  fixed_zero_not_literal

/-- The independently changed source is necessary: putting the original
one=true source into the same raw assembly refutes the canonical comparison
Laws, by reading its actual strict-let one-preservation Law. -/
theorem original_source_not_canonical :
    ¬ (comparisonTheory P P arrow).Holds (mixed B) := by
  intro holds
  have original := (comparisonTheoryFor_holds_iff_canonical arrow D B B (rawH B)
    interpretation interpretation_eq).mpr holds
  exact original_one_rejects_law
    (((comparisonTheoryFor_holds_iff arrow interpretation interpretation_eq _).mp original).2
      (.total true))

/-- No actual canonical comparison fixed model has the bad raw assembly as
its whole underlying structure; the original generated Law rejects it. -/
theorem original_source_not_model (C : ComparisonFixedModel arrow D) :
    C.model.obj ≠ mixed B := by
  intro same
  apply original_source_not_canonical
  rw [← same]
  exact C.model.property

end SHIGURE.SemanticChanges.LiteralMixedNonliteralReadbackExamples
