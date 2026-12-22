import Formal.SHIGURE.Part7.LocalReconstruction.RelativeSyntaxTransport
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.SingleObj

/-! # Distinct syntax transports over one record action in Setting 22.4

## Implementation notes

Use both nullary rules of a two-type instance of Definition 8.1. One
produces an actual output vertex, so the word comparisons must be given
on inhabited syntax. The other returns a Boolean which is invisible to
the record action of Construction 20.5. Its data and parameter move by
the same permutation. The trivial and standard actions of the input
group therefore have the same record transport and different effects
on this closed tree. Recording only output graphs would lose this choice.

All parallel comparison words are related because the output is a single
discrete record. We specify actual generating edges for the unit and
composition words before passing to those relations.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.AuxiliaryAction

open CategoryTheory ConstrainedChanges

/-- A single input with all permutations of its two labels as arrows. -/
abbrev Base := SingleObj (Equiv.Perm Bool)

/-- The object at which we query both transports of Construction 20.5. -/
abbrev point : Base := SingleObj.star (Equiv.Perm Bool)

/-- The input comparison exchanging the two labels in Setting 22.4. -/
def exchange : point ⟶ point :=
  (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Equiv.Perm Bool)

/-- Actions of the input group on the auxiliary carrier of Definition 8.1. -/
abbrev Action := Equiv.Perm Bool →* Equiv.Perm Bool

/-- The standard permutation action, to be compared with the trivial action `1`. -/
abbrev standard : Action := MonoidHom.id _

/-- A nullary symbol of Definition 8.1 for each of the two types.
The distinguished output is false and the auxiliary name is true. -/
def shape : RuleShape.{0} where
  TypeName := Bool
  outputType := false
  Rule := Bool
  arity _ := 0
  inputType _ i := Fin.elim0 i
  resultType := id

/-- The output is discrete and each auxiliary datum is a Boolean. -/
def carrier : Bool → Type
  | false => Discrete Unit
  | true => Bool

/-- Both nullary symbols accept every parameter and return it unchanged. -/
def rules : RuleData.{0,0} shape where
  Data := carrier
  Parameter := carrier
  domain _ := Set.univ
  interpret _ x := x.val.1

/-- Use the actual discrete groupoid for the output comparisons of Definition 8.1. -/
local instance outputGroupoid : Groupoid (rules.Data shape.outputType) :=
  inferInstanceAs (Groupoid (Discrete Unit))

/-- The single discrete record provides endpoints for every generating comparison. -/
local instance outputUnique : Subsingleton (rules.Data shape.outputType) :=
  inferInstanceAs (Subsingleton (Discrete Unit))

/-- Comparisons with fixed record endpoints have unique meanings in this example. -/
local instance outputHomUnique (x y : rules.Data shape.outputType) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton ((show Discrete Unit from x) ⟶ (show Discrete Unit from y)))

/-- The original groupoid of records receives each output generator
as the comparison between the evaluations of its actual endpoints. -/
def graph : RuleComparisonGraph rules where
  Edge _ _ := Unit
  meaning {x y} _ := eqToHom (Subsingleton.elim x.eval y.eval)

/-- Every pair of parallel words is related in this Chapter 8 presentation. -/
def presentation (_ : Base) : RulePresentation rules where
  graph := graph
  relation _ _ _ _ := True

/-- Both predicates in Definition 8.1 accept every value independently of syntax. -/
def allowed (_ : Base) : AdmissibleData rules := fun _ => Set.univ

/-- The one record action of Construction 20.5 shared by both lifts.
Its functors and all comparison components are identities. -/
def records : RuleRecordTransport (R := fun _ : Base => rules) allowed where
  map _ := 𝟭 _
  preserves _ _ h := h
  unit _ := Iso.refl _
  comp _ _ := Iso.refl _
  left_triangle _ _ := Subsingleton.elim _ _
  right_triangle _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _

/-- A single permutation acts simultaneously on the two auxiliary slots
of Definition 8.1 and fixes the output datum and output parameter. -/
def primitive (σ : Equiv.Perm Bool) : RuleMap rules rules where
  onData | false => id | true => σ
  onParameter | false => id | true => σ
  domain_mem _ _ := Set.mem_univ _
  interpret_comm r _ := by cases r <;> rfl

/-- Lift the input action to the primitive rules and to the unique
generator between each pair of transported output candidates. -/
def transport (ρ : Action) : RuleFamilyTransport (R := fun _ : Base => rules) presentation where
  raw τ := primitive (ρ τ)
  generators _ := ⟨fun _ => ()⟩
  relations _ _ _ _ _ _ := CategoryTheory.Quotient.sound _ trivial

/-- The single generating edge gives a free word between any two
vertices before the relations of Definition 8.1 are imposed. -/
def edge (x y : FreeRuleGroupoid graph) : x ⟶ y :=
  (Quiver.FreeGroupoid.of (RuleVertex graph)).map (X := x.as) (Y := y.as) ()

/-- Both comparison words in Definition 8.1 use actual edges with
the prescribed endpoints. All five equations are declared relations. -/
def comparisons (ρ : Action) : RuleComparisonWords (transport ρ) where
  unit _ x := edge _ x
  comp _ _ _ := edge _ _
  unit_edge _ {_ _} _ := trivial
  comp_edge {_ _ _} _ _ {_ _} _ := trivial
  left_triangle _ _ := trivial
  right_triangle _ _ := trivial
  pentagon _ _ _ _ := trivial

/-- Invariance and preservation on every type follow from full
admissibility in this instance of Definition 8.1. -/
theorem admissibility (ρ : Action) : RuleAdmissibility (transport ρ) allowed where
  invariant _ {_ _} _ := Iff.rfl
  transport _ _ _ _ := Set.mem_univ _

/-- Every generating edge and both comparison words have the required
meaning under the same fixed semantic transport of Construction 20.5. -/
theorem meanings (ρ : Action) : RuleWordMeanings (comparisons ρ) records where
  objects _ _ := rfl
  generators {_ _} _ {_ _} _ := Subsingleton.elim _ _
  unit _ _ := Subsingleton.elim _ _
  comp _ _ _ := Subsingleton.elim _ _

/-- A full Definition 8.1 lift over the common presentation and record action. -/
def extension (ρ : Action) : SyntaxTransport.Extension presentation records :=
  ⟨transport ρ, comparisons ρ, admissibility ρ, meanings ρ⟩

/-- Read all transport graphs and comparison words of Setting 22.4. -/
def table (ρ : Action) : (SyntaxTransport.rows presentation records).Data :=
  (SyntaxTransport.rows presentation records).assemble.symm (extension ρ)

/-- Reading and reassembling the checked table recovers the original
action on rules and generators, including its auxiliary type. -/
theorem movement_table (ρ : Action) :
    SyntaxTransport.movement presentation records (table ρ) = transport ρ :=
  congrArg Sigma.fst ((SyntaxTransport.rows presentation records).assemble.apply_symm_apply
    (extension ρ))

/-- Every output graph in Setting 22.4 is the same identity graph,
for all input arrows and all choices of auxiliary action. -/
theorem output_graph (ρ : Action) {a b : Base} (τ : a ⟶ b)
    (x y : rules.Data shape.outputType) :
    ((table ρ).1.1 a b τ).val.1.graph shape.outputType x y ↔ x = y :=
  SyntaxTransport.output_iff presentation records (table ρ) τ x y

/-- The data and parameter entries read from the full transport of
Setting 22.4 independently recover the given action at every input arrow. -/
theorem auxiliary_graphs (ρ : Action) {a b : Base} (τ : a ⟶ b) (p q : Bool) :
    (((table ρ).1.1 a b τ).val.1.graph true p q ↔ ρ τ p = q) ∧
    (((table ρ).1.1 a b τ).val.2.graph true p q ↔ ρ τ p = q) := by
  constructor
  · have h := congrArg (fun L : RuleFamilyTransport presentation => L.raw τ) (movement_table ρ)
    change ((GeneratorGraphs.rows presentation).assemble (table ρ).1).raw τ = _ at h
    rw [GeneratorGraphs.raw_entry] at h
    rw [TypeGraphs.data_entry, h]
    rfl
  · rw [SyntaxTransport.parameter_iff, movement_table]
    rfl

/-- At the exchange of the inputs, precisely the standard action sends
false to true on the two auxiliary graphs of Setting 22.4. -/
theorem exchange_entries :
    ¬ ((table 1).1.1 point point exchange).val.1.graph true false true ∧
    ((table standard).1.1 point point exchange).val.1.graph true false true ∧
    ¬ ((table 1).1.1 point point exchange).val.2.graph true false true ∧
    ((table standard).1.1 point point exchange).val.2.graph true false true := by
  obtain ⟨hd, hp⟩ := auxiliary_graphs 1 exchange false true
  obtain ⟨hd', hp'⟩ := auxiliary_graphs standard exchange false true
  exact ⟨fun h => Bool.false_ne_true (hd.mp h), hd'.mpr rfl,
    fun h => Bool.false_ne_true (hp.mp h), hp'.mpr rfl⟩

/-- The same record action of Construction 20.5 admits genuinely distinct
extensions, distinguished by one parameter query on the local tables. -/
theorem distinct_extensions :
    table 1 ≠ table standard ∧ extension 1 ≠ extension standard := by
  obtain ⟨_, _, hp, hp'⟩ := exchange_entries
  have h : table 1 ≠ table standard := by
    intro he
    rw [he] at hp
    exact hp hp'
  exact ⟨h, fun he => h (congrArg (SyntaxTransport.rows presentation records).assemble.symm he)⟩

/-- Each of the two nullary rules has an evaluation derivation in the
original Chapter 8 syntax, with the empty family of children. -/
private theorem nullary_evaluates (r : shape.Rule) (p : rules.Parameter r) :
    RuleEvaluates (R := rules) (RuleExpr.app (R := rules) r p (fun i => Fin.elim0 i)) p :=
  RuleEvaluates.app (R := rules) r p (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (Set.mem_univ _)

/-- A defined closed expression for each output or auxiliary parameter. -/
def leaf (r : shape.Rule) (p : rules.Parameter r) : RuleCandidate rules r :=
  ⟨.app r p (fun i => Fin.elim0 i), ⟨p, nullary_evaluates r p⟩⟩

/-- Evaluation of the actual candidate `leaf` recovers the supplied parameter. -/
theorem eval_leaf (r : shape.Rule) (p : rules.Parameter r) : (leaf r p).eval = p :=
  (RuleCandidate.eval_eq_iff _ _).mpr (nullary_evaluates r p)

/-- The reconstructed transport acts on the syntax tree of Definition 8.1
by replacing its parameter with the specified image. -/
theorem transported_leaf (ρ : Action) {a b : Base} (τ : a ⟶ b)
    (r : shape.Rule) (p : rules.Parameter r) :
    ((SyntaxTransport.movement presentation records (table ρ)).raw τ).candidate (leaf r p) =
      leaf r ((primitive (ρ τ)).onParameter r p) := by
  rw [movement_table]
  refine Subtype.ext ?_
  change RuleExpr.app (R := rules) r ((primitive (ρ τ)).onParameter r p)
    (fun j => (primitive (ρ τ)).expression (Fin.elim0 j)) =
    RuleExpr.app (R := rules) r ((primitive (ρ τ)).onParameter r p) (fun j => Fin.elim0 j)
  exact congrArg (RuleExpr.app (R := rules) r _) (funext fun i => Fin.elim0 i)

/-- At the same input exchange, the output leaf has the same transported
tree but the auxiliary leaf at false has two distinct transported trees. -/
theorem exchange_candidates :
    let f := (SyntaxTransport.movement presentation records (table 1)).raw exchange
    let g := (SyntaxTransport.movement presentation records (table standard)).raw exchange
    f.candidate (leaf false (Discrete.mk ())) = g.candidate (leaf false (Discrete.mk ())) ∧
    f.candidate (leaf true false) ≠ g.candidate (leaf true false) := by
  dsimp only
  rw [transported_leaf, transported_leaf, transported_leaf, transported_leaf]
  refine ⟨rfl, ?_⟩
  intro h
  have e := congrArg RuleCandidate.eval h
  rw [eval_leaf, eval_leaf] at e
  exact Bool.false_ne_true e

/-- The local soundness and relation hypotheses of Proposition 8.2 hold
by full admissibility and uniqueness of discrete record comparisons. -/
theorem sound (a : Base) : LocallySound rules (allowed a) ∧ RelationsSound (presentation a) :=
  ⟨fun _ _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Subsingleton.elim _ _⟩

/-- A genuine output vertex of the quotient syntax groupoid of Definition 8.1. -/
def output : SyntaxGroupoid (presentation point) :=
  ⟨⟨⟨leaf false (Discrete.mk ())⟩⟩⟩

/-- The evaluation comparison of Setting 22.4 reconstructed from either
transport is defined on an actual output vertex and returns its record. -/
theorem evaluation_output (ρ : Action) :
    (((SyntaxTransport.evaluation presentation records (table ρ)
      (fun a => (sound a).1) (fun a => (sound a).2)).app point).obj output).obj =
        Discrete.mk () :=
  eval_leaf false (Discrete.mk ())

end SHIGURE.Reconstruction.Relative.AuxiliaryAction
