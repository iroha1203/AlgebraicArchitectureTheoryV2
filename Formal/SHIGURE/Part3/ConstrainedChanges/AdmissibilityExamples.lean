import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleFamily

/-! # All-types admissibility and its actual family entrance

The output type has one discrete record. An independent auxiliary Boolean
type admits only true. The negative primitive map leaves the output and
all rule interpretations unchanged while negating that auxiliary datum.
The positive identity action is assembled through Definition 8.1 into the
actual evaluation pseudonatural comparison.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.Examples

open CategoryTheory CategoryTheory.Bicategory

/-- Two actual data types, with rules producing only the output type.
The auxiliary type is retained independently of its occurrence in syntax. -/
def admissibilityTwoSortShape : RuleShape.{0} where
  TypeName := Bool
  outputType := false
  Rule := PUnit
  arity _ := 0
  inputType _ i := Fin.elim0 i
  resultType _ := false

/-- The raw output is a one-record groupoid; the auxiliary raw data are
Booleans. The sole nullary rule has no restriction on its application. -/
def admissibilityTwoSortRule : RuleData admissibilityTwoSortShape where
  Data | false => Discrete PUnit | true => Bool
  Parameter _ := PUnit
  domain _ := Set.univ
  interpret _ _ := Discrete.mk PUnit.unit

/-- Expose the actual discrete output groupoid through the raw data. -/
instance admissibilityTwoSortGroupoid :
    Groupoid (admissibilityTwoSortRule.Data admissibilityTwoSortShape.outputType) :=
  inferInstanceAs (Groupoid (Discrete PUnit))

/-- The concrete output has one raw record; expose this fact through the
dependent data projection for the local fixture's equality comparisons. -/
private instance admissibilityOutputSubsingleton :
    Subsingleton (admissibilityTwoSortRule.Data admissibilityTwoSortShape.outputType) :=
  inferInstanceAs (Subsingleton (Discrete PUnit))

/-- Every comparison in this fixture's actual discrete output is unique.
Auxiliary Boolean data retain their two distinct raw values. -/
private instance admissibilityOutputHomSubsingleton
    (x y : admissibilityTwoSortRule.Data admissibilityTwoSortShape.outputType) :
    Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton
    ((show Discrete PUnit from x) ⟶ (show Discrete PUnit from y)))

/-- The auxiliary predicate is independent of all generated output syntax. -/
def admissibilityTwoSortAllowed : AdmissibleData admissibilityTwoSortRule
  | false => Set.univ
  | true => {true}

/-- Primitive identity maps satisfy both domain and interpretation equations
without receiving an admissibility assumption. -/
def admissibilityIdentityMap : RuleMap admissibilityTwoSortRule admissibilityTwoSortRule where
  onData _ x := x
  onParameter _ p := p
  domain_mem _ x := x.property
  interpret_comm _ _ := rfl

/-- A raw primitive map preserves the only output rule but negates auxiliary
Boolean data. It is valid as a RuleMap before admissibility is requested. -/
def admissibilityNegatingMap : RuleMap admissibilityTwoSortRule admissibilityTwoSortRule where
  onData | false => fun x => x | true => Bool.not
  onParameter _ p := p
  domain_mem _ _ := Set.mem_univ _
  interpret_comm _ _ := rfl

/-- Positive all-types instance: the identity preserves the independently
specified output and auxiliary predicates. -/
theorem admissibility_identity_preserves :
    admissibilityIdentityMap.PreservesAdmissible
      admissibilityTwoSortAllowed admissibilityTwoSortAllowed := by
  intro i x allowed
  exact allowed

/-- Negative all-types instance: the legal auxiliary datum true is sent to
false even though no output expression or output record is changed. -/
theorem admissibility_negation_not_preserves :
    ¬ admissibilityNegatingMap.PreservesAdmissible
      admissibilityTwoSortAllowed admissibilityTwoSortAllowed := by
  intro preserves
  exact Bool.false_ne_true (preserves true true rfl)

/-- The negative instance genuinely fixes the output action; its failure is
on the auxiliary admissibility condition alone. -/
theorem admissibility_negation_output_unchanged
    (x : admissibilityTwoSortRule.Data admissibilityTwoSortShape.outputType) :
    admissibilityNegatingMap.onData admissibilityTwoSortShape.outputType x = x := rfl

/-- A concrete comparison graph on the actual output candidates. -/
def admissibilityTwoSortGraph : RuleComparisonGraph admissibilityTwoSortRule where
  Edge _ _ := PUnit.{1}
  meaning {x y} _ := eqToHom (Subsingleton.elim x.eval y.eval)

/-- All parallel comparison words have the same meaning in the actual
one-record output groupoid. These relations do not constrain auxiliary data. -/
def admissibilityTwoSortPresentation : RulePresentation admissibilityTwoSortRule where
  graph := admissibilityTwoSortGraph
  relation _ _ _ _ := True

/-- The positive family has primitive identity maps on every data type. -/
def admissibilityIdentityFamily : RuleFamilyTransport
    (fun _ : Discrete PUnit => admissibilityTwoSortPresentation) where
  raw _ := admissibilityIdentityMap
  generators _ := ⟨fun _ => PUnit.unit⟩
  relations _ _ _ _ _ _ := CategoryTheory.Quotient.sound _ trivial

/-- The same output presentations also have a raw auxiliary-negating
family; Definition 8.1 must test and reject its all-types preservation. -/
def admissibilityNegatingFamily : RuleFamilyTransport
    (fun _ : Discrete PUnit => admissibilityTwoSortPresentation) where
  raw _ := admissibilityNegatingMap
  generators _ := ⟨fun _ => PUnit.unit⟩
  relations _ _ _ _ _ _ := CategoryTheory.Quotient.sound _ trivial

/-- Positive Definition 8.1 entrance: output comparison invariance and
all-types identity preservation are both proved on the raw data. -/
theorem admissibilityIdentityEntrance : RuleAdmissibility admissibilityIdentityFamily
    (fun _ => admissibilityTwoSortAllowed) := by
  constructor
  · intro a x y comparison
    exact ⟨fun _ => Set.mem_univ _, fun _ => Set.mem_univ _⟩
  · intro a b f
    exact admissibility_identity_preserves

/-- The raw auxiliary-negating family cannot enter Definition 8.1, even
though its sole output groupoid and output rule are unchanged. -/
theorem admissibility_negating_family_no_entrance :
    ¬ RuleAdmissibility admissibilityNegatingFamily
      (fun _ => admissibilityTwoSortAllowed) := by
  intro entrance
  exact admissibility_negation_not_preserves
    (entrance.transport (𝟙 (Discrete.mk PUnit.unit)))

/-- The entrance actually transports the independently admissible auxiliary
datum, rather than using only output admissibility in an evaluation proof. -/
theorem admissibility_auxiliary_transport :
    (admissibilityIdentityEntrance.mapAdmissibleData
      (𝟙 (Discrete.mk PUnit.unit)) true ⟨true, rfl⟩).val = true := rfl

/-- The raw record action is identity and has no admissibility predicate
among its input data. Its coherence is the ordinary identity coherence. -/
def admissibilityRawRecordAction : RawRuleRecordTransport
    (fun _ : Discrete PUnit => admissibilityTwoSortRule) where
  map _ := 𝟭 _
  unit _ := Iso.refl _
  comp _ _ := Iso.refl _
  left_triangle _ _ := by simp
  right_triangle _ _ := by simp
  pentagon _ _ _ _ := by simp

/-- Primitive syntax unit and composition comparisons exist at the actual
transported candidate endpoints. Their relations hold in the declared
parallel-word presentation. -/
def admissibilityIdentityWords : RuleComparisonWords admissibilityIdentityFamily where
  unit _ _ := (Quiver.FreeGroupoid.of (RuleVertex admissibilityTwoSortGraph)).map PUnit.unit
  comp _ _ _ := (Quiver.FreeGroupoid.of (RuleVertex admissibilityTwoSortGraph)).map PUnit.unit
  unit_edge a := by
    intro x y edge
    trivial
  comp_edge f g := by
    intro x y edge
    trivial
  left_triangle _ _ := trivial
  right_triangle _ _ := trivial
  pentagon _ _ _ _ := trivial

/-- The selected words have their actual discrete record meanings. This
constructs the primitive meaning package without assuming evaluation. -/
def admissibilityIdentityMeanings : RuleWordMeanings admissibilityIdentityWords
    (admissibilityRawRecordAction.restrict admissibilityIdentityEntrance (fun _ _ => rfl)) where
  objects _ _ := rfl
  generators f := by
    intro x y edge
    exact Subsingleton.elim _ _
  unit _ _ := Subsingleton.elim _ _
  comp _ _ _ := Subsingleton.elim _ _

/-- A working Proposition 8.2 comparison assembled through the Definition
8.1 entrance; output preservation is derived from all-types preservation.
The nullary rule and the declared relations are sound in the actual output. -/
def admissibilityIdentityEvaluation :=
  admissibilityIdentityEntrance.evaluationPseudonatural admissibilityIdentityWords
    admissibilityRawRecordAction (fun _ _ => rfl) admissibilityIdentityMeanings
    (fun _ _ _ _ _ _ => Set.mem_univ _)
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _)

end SHIGURE.ConstrainedChanges.Examples
