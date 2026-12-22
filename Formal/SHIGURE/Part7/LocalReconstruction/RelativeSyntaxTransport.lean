import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxComparisons
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxPresentations
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxWords
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypeTransport

/-! # The full Chapter 8 transport over given record tables (Setting 22.4)

## Implementation notes

Keep the tests from Definition 8.1 at their original strength. Invariance
is tested on all record comparisons and admissibility on all data types.
The other four tests compare raw outputs, generating arrows, unit words
and composite words with the *same* semantic transport. No local soundness
or completeness of the generating rules is required to read the data.
-/

noncomputable section

universe b h r u v e

namespace SHIGURE.Reconstruction.Relative.SyntaxTransport

open CategoryTheory ConstrainedChanges Geometry

variable {U : Type b} [Category.{h} U] {S : RuleShape.{r}}
  {H : U → RuleData.{r,u} S} [∀ a : U, Groupoid.{v} ((H a).Data S.outputType)]
  (P : ∀ a, RulePresentation.{r,u,v,e} (H a)) {Q : ∀ a, AdmissibleData (H a)}
  (T : RuleRecordTransport Q)

/-- All primitive transport choices over the prescribed semantic action. -/
abbrev Extension := Σ L : RuleFamilyTransport P,
  {W : RuleComparisonWords L // RuleAdmissibility L Q ∧ RuleWordMeanings W T}

/-- Read the two systems of graphs, the generator actions and the
comparison words, then check admissibility and their actual meanings. -/
def rows : Rows (Extension P T) :=
  (GeneratorGraphs.rows P).next fun L => (SyntaxWords.rows L).check fun W =>
    RuleAdmissibility L Q ∧ RuleWordMeanings W T

/-- The presentations themselves are read on all closed candidate pairs,
including relations between words of any finite length. -/
def withPresentations : Rows (Σ P : ∀ a, RulePresentation.{r,u,v,e} (H a), Extension P T) :=
  (Rows.family fun a => SyntaxPresentations.rows (H a)).next fun P => rows P T

variable (t : (rows P T).Data)

/-- The action on primitive types, parameters and generators in this table. -/
def movement : RuleFamilyTransport P := (GeneratorGraphs.rows P).assemble t.1

/-- The actual comparison words, before passage to the specified relations. -/
def words : RuleComparisonWords (movement P T t) :=
  (SyntaxWords.rows _).assemble t.2.val

/-- The recovered meanings compare each primitive action with this very T. -/
theorem meanings : RuleWordMeanings (words P T t) T := t.2.property.2

/-- Admissibility is tested even on types which cannot be outputs. -/
theorem admissible : RuleAdmissibility (movement P T t) Q := t.2.property.1

variable {a b : U} (τ : a ⟶ b)

/-- The two independently read output tables must agree on every input,
even on a disallowed record with no closed expression. -/
theorem output_iff (x : (H a).Data S.outputType) (y : (H b).Data S.outputType) :
    (t.1.1 a b τ).val.1.graph S.outputType x y ↔ (T.map τ).obj x = y := by
  rw [TypeGraphs.data_entry, (meanings P T t).objects]
  rfl

/-- Each parameter is determined at this arrow, irrespective of its
occurrence in the output vertices. -/
theorem parameter_iff (r : S.Rule) (p : (H a).Parameter r) (q : (H b).Parameter r) :
    (t.1.1 a b τ).val.2.graph r p q ↔ ((movement P T t).raw τ).onParameter r p = q :=
  TypeGraphs.parameter_entry _ _ _ _ _ _

/-- The local rule actions preserve the independent predicates on every type. -/
theorem preserves (d : Labels (H a)) (d' : Labels (H b)) :
    (TypeGraphs.localize d d' (Q a) (Q b) ((movement P T t).raw τ)).PreservesAdmissible
      (d.view (Q a)).predicates (d'.view (Q b)).predicates :=
  (TypeGraphs.localize_preserves _ _ _ _ _).mpr ((admissible P T t).transport τ)

/-- The genuine Chapter 8 evaluation comparison, when the rules and
relations are sound, uses exactly the graphs of this reconstruction. -/
def evaluation (legal : ∀ a, LocallySound (H a) (Q a))
    (relations : ∀ a, RelationsSound (P a)) :
    FamilyComparison (generatedSyntaxRuleFamily (words P T t)) (semanticRuleFamily T) :=
  evaluationPseudonatural (words P T t) T (meanings P T t) legal relations

end SHIGURE.Reconstruction.Relative.SyntaxTransport
