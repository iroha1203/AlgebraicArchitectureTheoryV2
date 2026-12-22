import Formal.SHIGURE.Part7.LocalReconstruction.RelativeTypeGraphs

/-! # Transport invisible on output records in Setting 22.4

## Implementation notes

The nullary rule of Definition 8.1 returns its Boolean parameter in an
auxiliary type. The two discrete output records are independent of this
rule. Observing only the output action of Construction 20.5 would lose
the motion of the closed expression `r(false)`. Separate graphs for the
data and the parameter let us test each proposed action before assembly.
Varying the domain and the admissible subset independently isolates the
two membership conditions from the interpretation equation.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.TypeExamples

open CategoryTheory ConstrainedChanges TypeGraphs

/-- In this instance of Definition 8.1 the output name is false and the
sole rule produces a value of the auxiliary type named true. -/
def shape : RuleShape.{0} where
  TypeName := Bool
  outputType := false
  Rule := Unit
  arity _ := 0
  inputType _ i := Fin.elim0 i
  resultType _ := true

/-- The nullary interpretation is the inclusion of the chosen domain of
parameters into the auxiliary carrier of Definition 8.1. -/
def rules (D : Set Bool) : RuleData.{0,0} shape where
  Data | false => Discrete Bool | true => Bool
  Parameter _ := Bool
  domain _ := {x | x.1 ∈ D}
  interpret _ x := x.val.1

/-- Proposed entries for Setting 22.4 fix all output records and act
independently by `f` on auxiliary data and `g` on parameters. -/
def actions (D : Set Bool) (f g : Bool → Bool) : Actions (rules D) (rules D) :=
  ((fun | false => id | true => f), fun _ => g)

/-- For this rule the two tests of `TypeGraphs.Valid` reduce to preservation
of the chosen domain and equality of the actions there. -/
theorem valid_iff (D : Set Bool) (f g : Bool → Bool) :
    Valid (rules D) (rules D) (actions D f g) ↔ Set.MapsTo g D D ∧ Set.EqOn f g D := by
  constructor
  · intro h
    exact ⟨fun p hp => h.domain () ⟨(p, fun i => Fin.elim0 i), hp⟩,
      fun p hp => h.value () ⟨(p, fun i => Fin.elim0 i), hp⟩⟩
  · rintro ⟨hd, hv⟩
    exact ⟨fun _ x => hd x.property, fun _ x => hv x.property⟩

/-- With full domain every simultaneous action, including both identity
and negation, passes the primitive tests in Setting 22.4. -/
theorem simultaneous_valid (f : Bool → Bool) :
    Valid (rules Set.univ) (rules Set.univ) (actions Set.univ f f) :=
  (valid_iff _ _ _).mpr ⟨fun _ _ => Set.mem_univ _, fun _ _ => rfl⟩

/-- Changing only one graph in Setting 22.4 breaks interpretation at the
legal parameter false, whichever of the two graphs is changed. -/
theorem single_flip_not_valid :
    ¬ Valid (rules Set.univ) (rules Set.univ) (actions Set.univ id Bool.not) ∧
    ¬ Valid (rules Set.univ) (rules Set.univ) (actions Set.univ Bool.not id) := by
  constructor
  · intro h
    exact Bool.false_ne_true (((valid_iff _ _ _).mp h).2 (Set.mem_univ false))
  · intro h
    exact Bool.false_ne_true (((valid_iff _ _ _).mp h).2 (Set.mem_univ false)).symm

/-- On the singleton domain the simultaneous flip still agrees on values,
but its parameter action violates the domain test of Definition 8.1. -/
theorem restricted_domain_test :
    Valid (rules {false}) (rules {false}) (actions {false} id id) ∧
    ¬ Valid (rules {false}) (rules {false}) (actions {false} Bool.not Bool.not) := by
  refine ⟨(valid_iff _ _ _).mpr ⟨fun _ h => h, fun _ _ => rfl⟩, ?_⟩
  intro h
  have bad : true = false := ((valid_iff _ _ _).mp h).1 (Set.mem_singleton false)
  exact Bool.false_ne_true bad.symm

/-- The forward domain test in Setting 22.4 permits a noninjective
parameter map. It can send the undefined parameter true into the domain,
even while the auxiliary data map fixes true. -/
theorem valid_without_domain_reflection :
    let D : Set Bool := {false}
    let a := actions D id (fun _ => false)
    Valid (rules D) (rules D) a ∧ true ∉ D ∧ a.2 () true ∈ D ∧ a.1 true true = true := by
  intro D a
  exact ⟨(valid_iff _ _ _).mpr ⟨fun _ _ => rfl, fun _ h => h⟩, Ne.symm Bool.false_ne_true,
    rfl, rfl⟩

/-- The two checked tables of Setting 22.4 for a simultaneous action on
the unrestricted nullary rule. -/
def tables (f : Bool → Bool) : (rows (rules Set.univ) (rules Set.univ)).Data :=
  (rows _ _).assemble.symm (maps _ _ ⟨actions Set.univ f f, simultaneous_valid f⟩)

/-- Assembly of `tables` returns the original map on the Chapter 8 rule. -/
theorem assemble_tables (f : Bool → Bool) :
    (rows _ _).assemble (tables f) = maps _ _ ⟨actions Set.univ f f, simultaneous_valid f⟩ :=
  Equiv.apply_symm_apply _ _

/-- Both signs of the same query distinguish identity and exchange on
each primitive table in Setting 22.4. -/
theorem graph_answers :
    (tables id).val.1.graph true false false ∧
    ¬ (tables id).val.1.graph true false true ∧
    (tables Bool.not).val.1.graph true false true ∧
    ¬ (tables Bool.not).val.1.graph true false false ∧
    (tables id).val.2.graph () false false ∧
    ¬ (tables id).val.2.graph () false true ∧
    (tables Bool.not).val.2.graph () false true ∧
    ¬ (tables Bool.not).val.2.graph () false false := by
  simp only [data_entry, parameter_entry, assemble_tables]
  exact ⟨rfl, Bool.false_ne_true, rfl, Ne.symm Bool.false_ne_true,
    rfl, Bool.false_ne_true, rfl, Ne.symm Bool.false_ne_true⟩

/-- The two local data tables differ, and so do the two parameter
tables, even though the full output actions of Construction 20.5 agree. -/
theorem same_output_different_tables :
    ((rows _ _).assemble (tables id)).onData shape.outputType =
      ((rows _ _).assemble (tables Bool.not)).onData shape.outputType ∧
    (tables id).val.1 ≠ (tables Bool.not).val.1 ∧
    (tables id).val.2 ≠ (tables Bool.not).val.2 := by
  obtain ⟨hd, _, _, hd', hp, _, _, hp'⟩ := graph_answers
  rw [assemble_tables, assemble_tables]
  exact ⟨rfl, fun h => hd' (h ▸ hd), fun h => hp' (h ▸ hp)⟩

/-- The nullary evaluation rule of Definition 8.1 applies directly at
every parameter in the full domain. -/
private theorem nullary_evaluates (p : Bool) :
    RuleEvaluates (R := rules Set.univ) (.app () p (fun i => Fin.elim0 i)) p :=
  RuleEvaluates.app (R := rules Set.univ) () p (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (Set.mem_univ p)

/-- The actual Chapter 8 candidate `r(p)` used to probe transport. -/
def leaf (p : Bool) : RuleCandidate (rules Set.univ) true :=
  ⟨.app () p (fun i => Fin.elim0 i), ⟨p, nullary_evaluates p⟩⟩

/-- Test the recovered primitive action on the actual candidate and
evaluation of Definition 8.1, including its parameter. -/
theorem eval_transported_leaf (f : Bool → Bool) (p : Bool) :
    (((rows _ _).assemble (tables f)).candidate (leaf p)).eval = f p := by
  rw [RuleMap.eval_candidate, assemble_tables]
  have h : (leaf p).eval = p := (RuleCandidate.eval_eq_iff _ _).mpr (nullary_evaluates p)
  rw [h]
  rfl

/-- The transported candidates of Setting 22.4 differ already at
`r(false)`, as witnessed by their Chapter 8 evaluations. -/
theorem transported_leaf_ne :
    ((rows _ _).assemble (tables id)).candidate (leaf false) ≠
      ((rows _ _).assemble (tables Bool.not)).candidate (leaf false) := by
  intro h
  have e := congrArg RuleCandidate.eval h
  rw [eval_transported_leaf, eval_transported_leaf] at e
  exact Bool.false_ne_true e

/-- Every simultaneous action satisfies the independent full predicates
on both types in Definition 8.1. -/
theorem preserves_all (f : Bool → Bool) :
    ((rows _ _).assemble (tables f)).PreservesAdmissible
      (fun _ => Set.univ) (fun _ => Set.univ) :=
  (preserves_iff _ _ _ _ _).mpr fun _ _ _ _ _ => Set.mem_univ _

/-- Restrict the independent admissibility predicate of Definition 8.1
to false at the auxiliary type, leaving both output records available. -/
def allowed : AdmissibleData (rules Set.univ)
  | false => Set.univ
  | true => {false}

/-- With the same application domain, a single positive auxiliary graph
entry now violates admissibility in Setting 22.4. -/
theorem auxiliary_admissibility_test :
    ((rows _ _).assemble (tables id)).PreservesAdmissible allowed allowed ∧
    ¬ ((rows _ _).assemble (tables Bool.not)).PreservesAdmissible allowed allowed := by
  constructor
  · rw [assemble_tables]
    intro i x hx
    cases i <;> exact hx
  · intro h
    obtain ⟨_, _, flip, _⟩ := graph_answers
    have bad : true = false :=
      (preserves_iff _ _ _ _ _).mp h true false true rfl flip
    exact Bool.false_ne_true bad.symm

end SHIGURE.Reconstruction.Relative.TypeExamples
