import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveConditionalRuleFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveNativeChangeExamples

/-! # Two generated integer changes in an independently tested conditional family

The two nullary operations emit zero and doubling. All integer multiples satisfy
the same primitive admissibility tests. A discrete Boolean witness specifies
which changes meet the additional condition in Equation (8.1).
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.ConditionalIntegerExamples

open CategoryTheory SHIGURE.SemanticChanges PrimitiveOutputRules
open NativeExamples (theory)

/-- The coefficient category consists of commutative algebras over the integers. -/
abbrev Base := CommAlgCat.{0} Int

/-- Each untested integer state is decorated with a Boolean witness. -/
def decorations : VariableNativeRecords.Decorations theory theory :=
  ((Functor.const (VariableNativeRecords.Base theory theory)ᵒᵖ).obj
    (Cat.of (Discrete Bool))).toPseudoFunctor'

/-- A decorated record for any integer multiple, independently of the grammar. -/
def multiple (k : Int) (w : Bool) : VariableNativeRecords.Raw decorations :=
  VariableNativeRecords.record decorations
    ⟨Interpretation.identity theory, NativeExamples.record 0 0 (fun n => k * n)⟩ ⟨w⟩

/-- Both nullary rule symbols have the distinguished record sort as output. -/
def shape : Shape where
  Aux := Empty
  Rule := Bool
  arity _ := 0
  input _ i := Fin.elim0 i
  result _ := none

/-- No non-output data sorts are needed by this grammar. -/
abbrev aux : shape.Aux → Type 1 := fun t => nomatch t

/-- Integer coefficient attached to each of the two rule names. -/
def coefficient (r : Bool) : Int := if r then 2 else 0

/-- The rule indexed by false emits zero; the one indexed by true emits doubling. -/
def operations : Operations shape (VariableNativeRecords.Raw decorations) aux where
  Parameter _ := PUnit
  domain _ := Set.univ
  interpret r _ := multiple (coefficient r) r

/-- Extra conditions are imposed after primitive admissibility by the conditional fiber. -/
abbrev extra (_ : Base) (_ : VariableNativeRecords.Raw decorations) := True

/-- The auxiliary predicates are vacuous because the grammar has only an output sort. -/
abbrev auxiliary (_ : Base) (t : shape.Aux) : Set (aux t) := nomatch t

/-- The output test is the same written Law and preservation test for every rule and coefficient. -/
abbrev predicates (b : Base) := variablePredicates (O := fun _ => operations) extra auxiliary b

/-- All integer multiples satisfy the independent tests, including the ungenerated triple. -/
theorem multiple_allowed (b : Base) (k : Int) (w : Bool) : multiple k w ∈ predicates b none :=
  NativeExamples.multiple_admissible k

/-- Each generator is locally sound because its value is an admissible integer multiple. -/
theorem local_sound (b : Base) : LocallySound operations.rules (predicates b) := by
  intro r p x hd _
  exact multiple_allowed b _ r

/-- Construct the closed candidate by its nullary evaluation derivation. -/
def candidate (r : Bool) : RuleCandidate operations.rules none :=
  ⟨.app r PUnit.unit (fun j => Fin.elim0 j), ⟨multiple (coefficient r) r,
    .app (R := operations.rules) r PUnit.unit (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _)⟩⟩

/-- The quotient evaluation's object is determined by the real nullary operation. -/
theorem candidate_value (r : Bool) : (candidate r).eval = multiple (coefficient r) r :=
  ((candidate r).eval_eq_iff _).2
    (.app (R := operations.rules) r PUnit.unit (fun j => Fin.elim0 j)
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (Set.mem_univ _))

/-- No primitive comparisons are specified as syntax generators in this two-symbol grammar. -/
def presentation : RulePresentation operations.rules where
  graph := { Edge := fun _ _ => Empty, meaning := fun e => nomatch e }
  relation _ _ _ _ := False

/-- Soundness check for Proposition 8.2. The integer presentation specifies no comparison relations,
so the relation hypothesis holds by empty elimination. -/
theorem relations : RelationsSound presentation := fun _ _ _ _ h => h.elim

/-- The object of the syntax quotient coming from either closed candidate. -/
def vertex (r : Bool) : SyntaxGroupoid presentation := ⟨⟨⟨candidate r⟩⟩⟩

/-- Transport the underlying data and parameters identically over coefficient maps. -/
private def identityMap : RuleMap operations.rules operations.rules where
  onData _ x := x
  onParameter _ x := x
  domain_mem _ x := x.property
  interpret_comm _ _ := rfl

/-- The empty edge presentation transports over every coefficient change. -/
def transport : RuleFamilyTransport (R := fun _ : Base => operations.rules) (fun _ => presentation) where
  raw _ := identityMap
  generators _ := { onGenerator := fun e => nomatch e }
  relations _ := fun _ _ _ _ h => h.elim

/-- Admissibility derives comparison invariance from the actual graph and Law tests. -/
def admitted : RuleAdmissibility transport predicates :=
  variableRuleAdmissibility (O := fun _ => operations) (extra := extra) (auxAllowed := auxiliary)
    (by intro a x y g h; exact h) (by intro a b f i x h; exact h)

/-- The output records and all their comparisons stay fixed during coefficient transport. -/
abbrev records := constantRawRecords decorations (fun _ : Base => operations)

/-- The raw action agrees with the same rule transport at the distinguished sort. -/
theorem objects {a b : Base} (f : a ⟶ b) (x : VariableNativeRecords.Raw decorations) :
    (records.map f).obj x = (transport.raw f).onData none x := rfl

/-- Coefficient comparison of the primitive diagrams comes from the identity square. -/
abbrev baseSquares := constantBaseTransport decorations (fun _ : Base => operations)

/-- All integer multiples carry the required source and target model proofs. -/
def admittedMultiple (b : Base) (k : Int) (w : Bool) :
    VariableNativeRecords.Adm decorations (extra b) := ⟨multiple k w, multiple_allowed b k w⟩

/-- The evaluation of either syntactic vertex lands in the same independent semantic category. -/
abbrev evaluated (b : Base) (r : Bool) : VariableNativeRecords.Adm decorations (extra b) :=
  evaluatedVariableRecord (P := fun _ => presentation) (O := fun _ => operations)
    (extra := extra) (auxAllowed := auxiliary) b (local_sound b) relations (vertex r)

/-- Evaluation yields the original decorated change, including the specified integer map. -/
theorem evaluated_eq (b : Base) (r : Bool) :
    evaluated b r = admittedMultiple b (coefficient r) r :=
  ObjectProperty.FullSubcategory.ext (candidate_value r)

/-- Fix the model of the standard integers at the source endpoint. -/
def fixedModel : ModelGroupoid TotalModel.{0} :=
  ⟨TotalModel.ofModel theory ⟨NativeExamples.integers 0, (NativeExamples.lawful_iff 0).2 rfl⟩⟩

/-- Read the source of the actual total-model change for an independently admissible record. -/
abbrev sourceOf (b : Base) (c : VariableNativeRecords.Adm decorations (extra b)) :
    ModelGroupoid TotalModel.{0} :=
  (EndpointChoice.source.functor TotalModel).obj ((variableReadout admitted records objects b).obj c)

/-- The evaluation of each candidate has the fixed source model. -/
def identification (b : Base) (r : Bool) : sourceOf b (evaluated b r) ≅ fixedModel :=
  eqToIso (by rw [evaluated_eq]; rfl)

/-- The first fiber product retains the specified source identification. -/
abbrev endpoints := variableEndpointFamily admitted records objects baseSquares .source fixedModel

/-- The discrete witness type transports identically along coefficient maps. -/
def values : Base ⥤ Type := (Functor.const Base).obj Bool

/-- Allowed subfunctor for Construction 8.8. The constant Boolean test singles out the true witness
independently of the multiplier in the integer change. -/
def marked : Subfunctor values where
  obj _ := {w | w = true}
  map _ := fun _ h => h

/-- Read the original decoration through the fixed endpoint, using its actual comparison on morphisms. -/
def observe (b : Base) : endpoints.obj ⟨b⟩ ⥤ Discrete Bool where
  obj x := x.fst.obj.of.fiber
  map g := VariableNativeRecords.witnessComparison decorations g.fst.hom
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Any parallel comparisons of Boolean observations agree in the discrete category. -/
private theorem obs_unique {x y : Discrete Bool} (f g : x ⟶ y) : f = g := Subsingleton.elim _ _

/-- The witness observation is natural over the coefficient category. -/
def evaluation : FamilyComparison endpoints (discreteValueFamily values) where
  app := observe
  naturality _ := NatIso.ofComponents (fun _ => Iso.refl _) (by intro x y g; exact obs_unique _ _)
  unit _ _ := obs_unique _ _
  composition _ _ _ := obs_unique _ _

/-- Equation (8.1) formed from the independently admissible records with marked witnesses. -/
abbrev conditional := variableConditionalFamily admitted records objects baseSquares .source fixedModel
  values marked evaluation

/-- Fix the candidate at any specified identification of its source. -/
abbrev fixed (b : Base) (r : Bool) (α : sourceOf b (evaluated b r) ≅ fixedModel) :
    endpoints.obj ⟨b⟩ :=
  variableFixedRecord admitted records objects baseSquares .source fixedModel b (evaluated b r) α

/-- Witness evaluation computes the rule's actual decoration for every choice of identification. -/
theorem observed (b : Base) (r : Bool) (α : sourceOf b (evaluated b r) ≅ fixedModel) :
    ((evaluation.app b).obj (fixed b r α)).as = r :=
  congrArg (fun c : VariableNativeRecords.Adm decorations (extra b) => c.obj.of.fiber.as) (evaluated_eq b r)

/-- The zero candidate cannot satisfy the Boolean test for any source identification. -/
theorem zero_rejected (b : Base) (α : sourceOf b (evaluated b false) ≅ fixedModel) :
    ((evaluation.app b).obj (fixed b false α)).as ∉ marked.obj b := by
  change ¬ ((evaluation.app b).obj (fixed b false α)).as = true
  exact fun h => Bool.noConfusion ((observed b false α).symm.trans h)

/-- The doubling candidate with a given identification satisfies the second pullback. -/
def doubling (b : Base) (α : sourceOf b (evaluated b true) ≅ fixedModel) :
    conditional.obj ⟨b⟩ :=
  variableConditionalCandidate admitted records objects baseSquares .source fixedModel values marked
    evaluation b (local_sound b) relations (vertex true) α (observed b true α)

/-- Recover the chosen identification, the actual value, and the independently tested source record. -/
theorem doubling_components (b : Base) (α : sourceOf b (evaluated b true) ≅ fixedModel) :
    (doubling b α).fst.iso = α ∧ (doubling b α).snd.as.val = true ∧
      (doubling b α).fst.fst = admittedMultiple b 2 true :=
  ⟨rfl, observed b true α, evaluated_eq b true⟩

/-- The actual change retained by both pullbacks is the total arrow of multiplication by two. -/
theorem doubling_actual (b : Base) (α : sourceOf b (evaluated b true) ≅ fixedModel) :
    ((variableChangeComparison admitted records objects baseSquares).app b).obj (doubling b α).fst.fst =
      ((variableChangeComparison admitted records objects baseSquares).app b).obj (admittedMultiple b 2 true) :=
  congrArg _ (doubling_components b α).2.2

/-- Read the carrier map of the recovered total arrow at any integer input. -/
theorem read_multiple (b : Base) (k a : Int) (w : Bool) :
    (((variableChangeComparison admitted records objects baseSquares).app b).obj
      (admittedMultiple b k w)).of.hom.fiber.hom.onSort () a = k * a := rfl

/-- Tripling enters the same conditional family directly from its independent admissibility proof. -/
def tripling (b : Base) : conditional.obj ⟨b⟩ :=
  variableConditionalRecord admitted records objects baseSquares .source fixedModel values marked
    evaluation b (admittedMultiple b 3 true) (Iso.refl _) rfl

/-- Induction on generated expressions detects their two possible root outputs. -/
private theorem generated_multiple (e : RuleCandidate operations.rules none) :
    ∃ r : Bool, (⟨none, e.eval⟩ : Sigma operations.rules.Data) = ⟨none, multiple (coefficient r) r⟩ := by
  let roots : AdmissibleData operations.rules := fun t z =>
    ∃ r : Bool, (⟨t, z⟩ : Sigma operations.rules.Data) = ⟨none, multiple (coefficient r) r⟩
  have closed : LocallySound operations.rules roots := by
    intro r p args hd _
    exact ⟨r, rfl⟩
  exact e.admissible roots closed

/-- Equality of raw records with fixed endpoints forces equality of the integer multipliers. -/
private theorem multiplier_eq {k l : Int} {v w : Bool} (h : multiple k v = multiple l w) : k = l := by
  have hc : HEq (VariableNativeRecords.original decorations (multiple k v)).change.f
      (VariableNativeRecords.original decorations (multiple l w)).change.f :=
    h ▸ HEq.rfl
  have maps : (fun (_ : Unit) (a : Int) => k * a) = (fun (_ : Unit) (a : Int) => l * a) :=
    eq_of_heq hc
  simpa using congrFun (congrFun maps ()) (1 : Int)

/-- The admitted conditional triple lies outside the image of every candidate in the grammar. -/
theorem tripling_not_generated (b : Base) (x : SyntaxGroupoid presentation) :
    x.as.as.candidate.eval ≠ (tripling b).fst.fst.obj := by
  intro equality
  obtain ⟨r, hr⟩ := generated_multiple x.as.as.candidate
  have h : multiple 3 true = multiple (coefficient r) r :=
    equality.symm.trans (eq_of_heq (Sigma.mk.inj_iff.mp hr).2)
  have bad := multiplier_eq h
  cases r with
  | false => exact (by decide : (3 : Int) ≠ 0) bad
  | true => exact (by decide : (3 : Int) ≠ 2) bad

end SHIGURE.ConstrainedChanges.ConditionalIntegerExamples
