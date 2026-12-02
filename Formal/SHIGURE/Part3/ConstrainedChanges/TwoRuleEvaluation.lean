import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRuleExamples

/-! # Actual two-rule evaluations of Example 8.3

The two primitive nullary rules have exactly two closed candidates. Both
return the same actual identity change. The sparse comparison presentation
fails fullness; adding a bridge and parallel-word uniqueness repairs it.
Keeping the rule names in the semantic records gives the other repair.

## Implementation notes

The semantic record groupoid is induced from an actual identity change in
a terminal discrete model category. Its comparisons are thin, as in the
example. The candidate enumeration uses the original application domains
and the constructors of `RuleEvaluates`, rather than a separate two-point
syntax model. All three conclusions concern `evaluationFunctor` itself.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.Examples

open CategoryTheory CategoryTheory.Limits SHIGURE.SemanticChanges

/-- Example 8.3 has two primitive rule names, one output sort, and no
input positions. Both rules are genuinely nullary. -/
def twoRuleShape : RuleShape.{0} where
  TypeName := Unit
  outputType := ()
  Rule := Bool
  arity := fun _ => 0
  inputType := fun _ i => Fin.elim0 i
  resultType := fun _ => ()

/-- The actual primitive data with arbitrary independently chosen
interpretations of the two rule names. Each application domain is full. -/
def twoNullaryRules (D : Type) (value : Bool → D) : RuleData twoRuleShape where
  Data := fun _ => D
  Parameter := fun _ => PUnit.{1}
  domain := fun _ => Set.univ
  interpret := fun r _ => value r

/-- Expose the original semantic groupoid through the raw output-data
projection, without changing its objects or comparisons. -/
instance twoNullaryRuleOutputGroupoid {D : Type} [Groupoid D] (value : Bool → D) :
    Groupoid ((twoNullaryRules D value).Data twoRuleShape.outputType) :=
  inferInstanceAs (Groupoid D)

/-- Encode a named candidate using its original nullary application and
an explicit evaluation derivation on the declared application domain. -/
def twoRuleCandidate {D : Type} (value : Bool → D) (r : Bool) :
    RuleCandidate (twoNullaryRules D value) () :=
  ⟨.app r PUnit.unit (fun i => Fin.elim0 i), ⟨value r,
    .app (R := twoNullaryRules D value) r PUnit.unit
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (Set.mem_univ _)⟩⟩

/-- Decode the root primitive rule of actual closed syntax. -/
def twoRuleExpressionName {D : Type} (value : Bool → D) :
    {i : Unit} → RuleExpr (twoNullaryRules D value) i → Bool
  | _, .app r _ _ => r

/-- A raw expression has only its root name: its parameter is unique
and its declared zero-input family is empty, at every possible sort index. -/
private theorem twoRuleExpression_eta {D : Type} (value : Bool → D) :
    {i : Unit} → (expression : RuleExpr (twoNullaryRules D value) i) →
    HEq expression (twoRuleCandidate value (twoRuleExpressionName value expression)).val
  | _, .app r p args => by
      cases p
      have hargs : args = (fun i => Fin.elim0 i) :=
        funext fun i => Fin.elim0 i
      subst args
      rfl

/-- The actual candidate set consists of precisely the two original
nullary applications, including their domain-definedness certificates. -/
def twoRuleCandidateEquiv {D : Type} (value : Bool → D) :
    RuleCandidate (twoNullaryRules D value) () ≃ Bool where
  toFun e := twoRuleExpressionName value e.val
  invFun := twoRuleCandidate value
  left_inv := by
    rintro ⟨expression, defined⟩
    apply Subtype.ext
    exact (eq_of_heq (twoRuleExpression_eta value expression)).symm
  right_inv _ := rfl

/-- Primitive interpretation is the actual value of each encoded
candidate, by the original recursive evaluation relation. -/
theorem twoRuleCandidate_eval {D : Type} (value : Bool → D) (r : Bool) :
    (twoRuleCandidate value r).eval = value r :=
  (RuleCandidate.eval_eq_iff _ _).2
    (.app (R := twoNullaryRules D value) r PUnit.unit
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (Set.mem_univ _))

/-- The root-name enumeration computes the value of every actual
candidate, rather than merely classifying an unrelated two-point model. -/
theorem twoRuleCandidate_eval_name {D : Type} (value : Bool → D)
    (e : RuleCandidate (twoNullaryRules D value) ()) :
    e.eval = value (twoRuleCandidateEquiv value e) := by
  calc
    e.eval = (twoRuleCandidate value (twoRuleCandidateEquiv value e)).eval :=
      congrArg RuleCandidate.eval ((twoRuleCandidateEquiv value).left_inv e).symm
    _ = value (twoRuleCandidateEquiv value e) := twoRuleCandidate_eval value _

/-- Both primitive interpretations satisfy the independent all-records
admissibility predicate, including their zero-input clauses. -/
theorem twoNullaryRules_locallySound {D : Type} (value : Bool → D) :
    LocallySound (twoNullaryRules D value) (fun _ => Set.univ) := by
  intro r p values defined inputs
  exact Set.mem_univ _

/-- The sparse primitive graph has no comparison edges between the
actual candidates. Categorical identities arise only in its free groupoid. -/
def twoRuleSparseGraph {D : Type} [Groupoid D] (value : Bool → D) :
    RuleComparisonGraph (twoNullaryRules D value) where
  Edge _ _ := PEmpty.{1}
  meaning edge := PEmpty.elim edge

/-- No further parallel-word relations are imposed in the sparse
presentation of the actual candidates. -/
def twoRuleSparsePresentation {D : Type} [Groupoid D] (value : Bool → D) :
    RulePresentation (twoNullaryRules D value) where
  graph := twoRuleSparseGraph value
  relation := fun _ _ _ _ => False

/-- The empty list of specified relations is sound for each actual
primitive interpretation. -/
theorem twoRuleSparse_relationsSound {D : Type} [Groupoid D] (value : Bool → D) :
    RelationsSound (twoRuleSparsePresentation value) := by
  intro x y f g relation
  exact relation.elim

/-- The sparse evaluation is precisely the generic evaluation functor
on the actual primitive two-rule presentation and independent predicate. -/
def twoRuleSparseEvaluation {D : Type} [Groupoid D] (value : Bool → D) :=
  evaluationFunctor (twoRuleSparsePresentation value) (fun _ => Set.univ)
    (twoNullaryRules_locallySound value) (twoRuleSparse_relationsSound value)

/-- The actual syntax object associated with a named candidate. -/
def twoRuleSparseObject {D : Type} [Groupoid D] (value : Bool → D) (r : Bool) :
    SyntaxGroupoid (twoRuleSparsePresentation value) :=
  ⟨⟨⟨twoRuleCandidate value r⟩⟩⟩

/-- A name detector on actual sparse free syntax. Empty primitive edge
types give its arrow action without postulating missing comparisons. -/
def twoRuleSparseFreeDetector {D : Type} [Groupoid D] (value : Bool → D) :
    FreeRuleGroupoid (twoRuleSparseGraph value) ⥤ Discrete Bool :=
  Quiver.FreeGroupoid.lift
    { obj := fun e => ⟨twoRuleCandidateEquiv value e.candidate⟩
      map := fun edge => PEmpty.elim edge }

/-- The actual name detector descends through the sparse relation
quotient, retaining the two distinguishable rule names. -/
def twoRuleSparseDetector {D : Type} [Groupoid D] (value : Bool → D) :
    SyntaxGroupoid (twoRuleSparsePresentation value) ⥤ Discrete Bool :=
  CategoryTheory.Quotient.lift _ (twoRuleSparseFreeDetector value)
    (by intro x y f g relation; exact relation.elim)

/-- An edge of the symmetrified sparse graph is impossible in either
orientation, because there was no original primitive comparison. -/
private theorem sparseSymmetricArrow_false {D : Type} [Groupoid D]
    (value : Bool → D)
    {x y : Quiver.Symmetrify (RuleVertex (twoRuleSparseGraph value))} (edge : x ⟶ y) :
    False := by
  change PEmpty.{1} ⊕ PEmpty.{1} at edge
  cases edge with
  | inl edge => exact PEmpty.elim edge
  | inr edge => exact PEmpty.elim edge

/-- Every sparse comparison path is constant. This proves uniqueness
before passing to either of the two genuine mathlib quotients. -/
private instance sparsePathHomSubsingleton {D : Type} [Groupoid D]
    (value : Bool → D)
    (x y : Paths (Quiver.Symmetrify (RuleVertex (twoRuleSparseGraph value)))) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro p q
  cases p with
  | nil =>
      cases q with
      | nil => rfl
      | cons path edge => exact (sparseSymmetricArrow_false value edge).elim
  | cons path edge => exact (sparseSymmetricArrow_false value edge).elim

/-- The original free sparse groupoid has at most one comparison
between each pair, proved from the actual empty-edge path construction. -/
private instance sparseFreeHomSubsingleton {D : Type} [Groupoid D]
    (value : Bool → D) (x y : FreeRuleGroupoid (twoRuleSparseGraph value)) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  refine Quot.inductionOn f (fun p => Quot.inductionOn g (fun q => ?_))
  exact congrArg (Quot.mk _) (Subsingleton.elim p q)

/-- Taking the specified sparse quotient preserves the just-proved
uniqueness of comparisons between actual candidates. -/
instance twoRuleSparseHomSubsingleton {D : Type} [Groupoid D]
    (value : Bool → D) (x y : SyntaxGroupoid (twoRuleSparsePresentation value)) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  refine Quot.inductionOn f (fun p => Quot.inductionOn g (fun q => ?_))
  exact congrArg (Quot.mk _)
    (@Subsingleton.elim _ (sparseFreeHomSubsingleton value x.as y.as) p q)

/-- A terminal actual model category, with the unique model kept as a
mathlib discrete object. -/
abbrev TwoRuleTerminalModels := Discrete PUnit.{1}

/-- The semantic value shared by both rules is an actual identity
change, formed in the original `ChangeGroupoid` construction. -/
def twoRuleIdentityChange : ChangeGroupoid TwoRuleTerminalModels :=
  change _ (𝟙 (Discrete.mk PUnit.unit))

/-- The one semantic record retains all comparisons of that actual
identity change. This ambient terminal model has no nontrivial stabilizer. -/
abbrev TwoRuleIdentityRecords := InducedCategory
  (ChangeGroupoid TwoRuleTerminalModels) (fun _ : PUnit.{1} => twoRuleIdentityChange)

/-- The induced semantic record type has its original groupoid structure. -/
instance twoRuleIdentityRecordGroupoid : Groupoid TwoRuleIdentityRecords :=
  inferInstanceAs (Groupoid (InducedCategory
    (ChangeGroupoid TwoRuleTerminalModels) (fun _ : PUnit.{1} => twoRuleIdentityChange)))

/-- Thinness follows from the actual terminal model's two discrete
endpoint comparisons, rather than being imposed on a nonrigid record. -/
instance twoRuleIdentityRecordHomSubsingleton (x y : TwoRuleIdentityRecords) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  apply InducedCategory.hom_ext
  apply Core.hom_ext
  apply Arrow.hom_ext <;> apply Subsingleton.elim

/-- The semantic record forgetful functor reads the original actual
identity change and all its inherited comparison arrows. -/
def twoRuleIdentityReadout : TwoRuleIdentityRecords ⥤ ChangeGroupoid TwoRuleTerminalModels :=
  inducedFunctor (fun _ : PUnit.{1} => twoRuleIdentityChange)

/-- Both actual primitive rules return the same semantic record. -/
def twoRuleIdentityValue : Bool → TwoRuleIdentityRecords := fun _ => PUnit.unit

/-- The actual raw output type remains the one semantic record after
projection through the two-rule data, with no condition on other data. -/
private instance twoRuleIdentityOutputSubsingleton :
    Subsingleton ((twoNullaryRules TwoRuleIdentityRecords twoRuleIdentityValue).Data
      twoRuleShape.outputType) :=
  inferInstanceAs (Subsingleton PUnit.{1})

/-- Thinness of the concrete raw output comparisons is inherited from
the terminal actual identity record, through its data projection. -/
private instance twoRuleIdentityOutputHomSubsingleton
    (x y : (twoNullaryRules TwoRuleIdentityRecords twoRuleIdentityValue).Data
      twoRuleShape.outputType) : Subsingleton (x ⟶ y) :=
  twoRuleIdentityRecordHomSubsingleton x y

/-- The all-allowed full subcategory keeps the concrete terminal
record's unique comparisons; this does not impose thinness on general data. -/
private instance twoRuleIdentityAdmissibleHomSubsingleton
    (x y : AdmissibleGroupoid
      (twoNullaryRules TwoRuleIdentityRecords twoRuleIdentityValue) (fun _ => Set.univ)) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  apply ObjectProperty.hom_ext
  exact @Subsingleton.elim _ (twoRuleIdentityOutputHomSubsingleton x.obj y.obj) f.hom g.hom

/-- The actual evaluation derivation confirms that each rule produces
the same identity record. -/
theorem twoRuleCandidate_identity_eval (r : Bool) :
    (twoRuleCandidate twoRuleIdentityValue r).eval = PUnit.unit :=
  twoRuleCandidate_eval twoRuleIdentityValue r

/-- Each of the two actual candidates evaluates to the same original
identity change after the record-forgetting functor. -/
theorem twoRuleCandidate_same_identity_change (r : Bool) :
    twoRuleIdentityReadout.obj (twoRuleCandidate twoRuleIdentityValue r).eval =
      twoRuleIdentityChange := rfl

/-- Example 8.3: the actual evaluation functor cannot lift the semantic
identity comparison between its two distinct named candidates. -/
theorem twoRuleSparseEvaluation_not_full :
    ¬ (twoRuleSparseEvaluation twoRuleIdentityValue).Full := by
  intro full
  letI := full
  let x := twoRuleSparseObject twoRuleIdentityValue false
  let y := twoRuleSparseObject twoRuleIdentityValue true
  let semanticComparison : (twoRuleSparseEvaluation twoRuleIdentityValue).obj x ⟶
      (twoRuleSparseEvaluation twoRuleIdentityValue).obj y :=
    ObjectProperty.homMk (InducedCategory.homMk (𝟙 twoRuleIdentityChange))
  let lifted : x ⟶ y := (twoRuleSparseEvaluation twoRuleIdentityValue).preimage semanticComparison
  exact Bool.false_ne_true
    (Discrete.eq_of_hom ((twoRuleSparseDetector twoRuleIdentityValue).map lifted))

/-- The repaired graph uses the same actual candidates and adds exactly
one bridge from the first rule name to the second. -/
def twoRuleRepairedGraph : RuleComparisonGraph
    (twoNullaryRules TwoRuleIdentityRecords twoRuleIdentityValue) where
  Edge x y := PLift (twoRuleCandidateEquiv twoRuleIdentityValue x = false ∧
    twoRuleCandidateEquiv twoRuleIdentityValue y = true)
  meaning _ := InducedCategory.homMk (𝟙 twoRuleIdentityChange)

/-- The explicit uniqueness relations identify every pair of parallel
words on the repaired graph of the same original candidates. -/
def twoRuleRepairedPresentation : RulePresentation
    (twoNullaryRules TwoRuleIdentityRecords twoRuleIdentityValue) where
  graph := twoRuleRepairedGraph
  relation := fun _ _ _ _ => True

/-- The actual terminal record comparisons make the repaired parallel
word relations sound. -/
theorem twoRuleRepaired_relationsSound : RelationsSound twoRuleRepairedPresentation := by
  intro x y f g relation
  exact Subsingleton.elim _ _

/-- The repaired functor is the original generic evaluation, on the
same primitive rule data and the repaired comparison presentation. -/
def twoRuleRepairedEvaluation :=
  evaluationFunctor twoRuleRepairedPresentation (fun _ => Set.univ)
    (twoNullaryRules_locallySound twoRuleIdentityValue) twoRuleRepaired_relationsSound

/-- The single bridge and its formal inverse connect every pair of
actual candidates, using their domain-sensitive name enumeration. -/
private def repairedFreeComparison
    (x y : FreeRuleGroupoid twoRuleRepairedGraph) : x ⟶ y := by
  rcases x with ⟨⟨xc⟩⟩
  rcases y with ⟨⟨yc⟩⟩
  cases hx : twoRuleCandidateEquiv twoRuleIdentityValue xc
  · cases hy : twoRuleCandidateEquiv twoRuleIdentityValue yc
    · have hc : xc = yc := (twoRuleCandidateEquiv twoRuleIdentityValue).injective
        (hx.trans hy.symm)
      subst yc
      exact 𝟙 _
    · exact (Quiver.FreeGroupoid.of (RuleVertex twoRuleRepairedGraph)).map
        (PLift.up ⟨hx, hy⟩)
  · cases hy : twoRuleCandidateEquiv twoRuleIdentityValue yc
    · exact Groupoid.inv
        ((Quiver.FreeGroupoid.of (RuleVertex twoRuleRepairedGraph)).map
          (PLift.up ⟨hy, hx⟩))
    · have hc : xc = yc := (twoRuleCandidateEquiv twoRuleIdentityValue).injective
        (hx.trans hy.symm)
      subst yc
      exact 𝟙 _

/-- The imposed actual parallel-word relations give exactly one
comparison between any fixed pair of repaired syntax objects. -/
instance twoRuleRepairedHomSubsingleton (x y : SyntaxGroupoid twoRuleRepairedPresentation) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  refine Quot.inductionOn f (fun p => Quot.inductionOn g (fun q => ?_))
  exact CategoryTheory.Quotient.sound _ (show True from trivial)

/-- Example 8.3: adding the bridge and its uniqueness relations makes
actual candidate evaluation an equivalence with the same semantic records. -/
theorem twoRuleRepairedEvaluation_isEquivalence : twoRuleRepairedEvaluation.IsEquivalence := by
  letI : twoRuleRepairedEvaluation.Full :=
    ⟨fun {x y} f =>
      ⟨(CategoryTheory.Quotient.functor twoRuleRepairedPresentation.relation).map
        (repairedFreeComparison x.as y.as), Subsingleton.elim _ _⟩⟩
  letI : twoRuleRepairedEvaluation.Faithful :=
    ⟨fun _ => Subsingleton.elim _ _⟩
  letI : twoRuleRepairedEvaluation.EssSurj :=
    ⟨fun y => ⟨⟨⟨⟨twoRuleCandidate twoRuleIdentityValue false⟩⟩⟩,
      ⟨eqToIso (by
        apply ObjectProperty.FullSubcategory.ext
        exact Subsingleton.elim _ _)⟩⟩⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The alternative primitive interpretation retains the rule name in
the semantic record, without adding any syntactic comparison edge. -/
def twoRuleRetainedValue : Bool → Discrete Bool := Discrete.mk

/-- The concrete retained-name semantic target is discrete even after
restricting to its independent all-records admissibility predicate. -/
private instance twoRuleRetainedAdmissibleHomSubsingleton
    (x y : AdmissibleGroupoid
      (twoNullaryRules (Discrete Bool) twoRuleRetainedValue) (fun _ => Set.univ)) :
    Subsingleton (x ⟶ y) := by
  constructor
  intro f g
  apply ObjectProperty.hom_ext
  exact @Subsingleton.elim _
    (inferInstanceAs (Subsingleton ((show Discrete Bool from x.obj) ⟶
      (show Discrete Bool from y.obj)))) f.hom g.hom

/-- Keeping the rule name really changes the raw primitive evaluation
of each original candidate to its corresponding discrete record. -/
theorem twoRuleCandidate_retained_eval (r : Bool) :
    (twoRuleCandidate twoRuleRetainedValue r).eval = Discrete.mk r :=
  twoRuleCandidate_eval twoRuleRetainedValue r

/-- Forgetting the retained name maps either semantic record to the
same original terminal identity change. -/
def twoRuleRetainedReadout : Discrete Bool ⥤ ChangeGroupoid TwoRuleTerminalModels :=
  (Functor.const (Discrete Bool)).obj twoRuleIdentityChange

/-- The actual name-retaining evaluation still projects to precisely
the identity change used by the name-forgetting interpretation. -/
theorem twoRuleRetainedEvaluation_same_identity_change (r : Bool) :
    twoRuleRetainedReadout.obj
      ((twoRuleSparseEvaluation twoRuleRetainedValue).obj
        (twoRuleSparseObject twoRuleRetainedValue r)).obj = twoRuleIdentityChange := rfl

/-- Example 8.3's other repair: the original sparse actual evaluation
is fully faithful when its primitive semantic records retain the names. -/
theorem twoRuleRetainedEvaluation_fullyFaithful :
    (twoRuleSparseEvaluation twoRuleRetainedValue).Full ∧
      (twoRuleSparseEvaluation twoRuleRetainedValue).Faithful := by
  constructor
  · constructor
    intro x y f
    have nameEq := Discrete.eq_of_hom f.hom
    change x.as.as.candidate.eval.as = y.as.as.candidate.eval.as at nameEq
    rw [twoRuleCandidate_eval_name twoRuleRetainedValue x.as.as.candidate,
      twoRuleCandidate_eval_name twoRuleRetainedValue y.as.as.candidate] at nameEq
    have candidateEq : x.as.as.candidate = y.as.as.candidate :=
      (twoRuleCandidateEquiv twoRuleRetainedValue).injective nameEq
    have objectEq : x = y := by
      apply CategoryTheory.Quotient.ext
      apply CategoryTheory.Quotient.ext
      apply RuleVertex.ext
      exact candidateEq
    exact ⟨eqToHom objectEq, Subsingleton.elim _ _⟩
  · exact ⟨fun _ => Subsingleton.elim _ _⟩

end SHIGURE.ConstrainedChanges.Examples
