import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveNativeChanges

/-! # Detecting independent Law and state-map failures in raw changes

The written unit Law uses two variables: whenever the first variable is the
nullary operation's value, adding it on the left fixes the second variable.
-/

namespace SHIGURE.ConstrainedChanges.NativeExamples

open CategoryTheory

/-- The Boolean labels name the nullary zero and binary addition, respectively. -/
def signature : Signature.{0} where
  SortType := Unit
  Total := Bool
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity
    | false => ⟨[], ()⟩
    | true => ⟨[(), ()], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Integers with ordinary addition and an arbitrary distinguished zero candidate. -/
def integers (z : Int) : Structure signature where
  carrier _ := Int
  total
    | false, _ => z
    | true, a => a .here + a (.there .here)
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- The graph sequent expressing the left unit equation. -/
def leftUnit : Law signature where
  context := [(), ()]
  input := .atom (.graph (.total false) (fun j => nomatch j) .here)
  conclusion := .atom (.graph (.total true) (fun j => j) (.there .here))

/-- Require precisely the left unit equation on the two primitive operations. -/
def theory : Theory.{0} := ⟨signature, Unit, fun _ => leftUnit⟩

/-- The written Law detects the distinguished integer, including before testing any state map. -/
theorem lawful_iff (z : Int) : theory.Holds (integers z) ↔ z = 0 := by
  constructor
  · intro h
    let a : Assignment (integers z).carrier [(), ()] :=
      Assignment.cons z (Assignment.cons (0 : Int) Assignment.empty)
    have e := h () a (((integers z).graph_total_iff false _ _).2 rfl)
    have value := ((integers z).graph_total_iff true _ _).1 e
    change z + 0 = 0 at value
    simpa using value
  · rintro rfl name a h
    have hz := ((integers 0).graph_total_iff false _ _).1 h
    change (0 : Int) = a .here at hz
    apply ((integers 0).graph_total_iff true _ _).2
    change Int.add (a .here) (a (.there .here)) = a (.there .here)
    rw [← hz]
    exact @zero_add Int _ (a (.there .here))

/-- A candidate along the identity translation can be formed for arbitrary endpoint zeros. -/
def record (z w : Int) (f : Int → Int) : RawNativeChange (Interpretation.identity theory) :=
  ⟨integers z, integers w, fun _ => f⟩

/-- Evaluation of the identity replacement recovers the original graph on any raw structure. -/
private theorem identity_graph {T : Theory.{0}} (A : Structure T.signature) (op : Operation T.signature)
    (a : Assignment A.carrier op.arity.inputs) (y : A.carrier op.arity.output) :
    ((Interpretation.identity T).translation.operation op).Evaluates A (a.mapSorts id) y ↔
      A.Graph op a y := by
  apply Term.evaluates_app_at
  intro s j
  exact (Term.evaluates_var_iff _ _ _ _).2 (Assignment.mapSorts_apply id a j)

/-- The two graph tests compute as zero preservation and additivity, even for unlawful endpoints. -/
theorem preserves_iff (z w : Int) (f : Int → Int) :
    (record z w f).rawPrimitivePreserves ↔ f z = w ∧ ∀ a b, f (a + b) = f a + f b := by
  constructor
  · intro hp
    have edge (g : Bool) (a : Assignment (integers z).carrier (signature.totalArity g).inputs) :=
      (identity_graph (T := theory) (integers w) (.total g) (a.map (fun _ => f)) _).1
        (hp.operation (.total g) a _ (((integers z).graph_total_iff g a _).2 rfl))
    constructor
    · exact (((integers w).graph_total_iff false _ _).1 (edge false Assignment.empty)).symm
    · intro a b
      exact (((integers w).graph_total_iff true _ _).1
        (edge true (Assignment.cons a (Assignment.cons b Assignment.empty)))).symm
  · rintro ⟨hz, ha⟩
    constructor
    · intro op a y hy
      apply (identity_graph (T := theory) (integers w) op (a.map (fun _ => f)) _).2
      cases op with
      | total g =>
        obtain rfl := ((integers z).graph_total_iff g a y).1 hy
        apply ((integers w).graph_total_iff g _ _).2
        cases g with
        | false => exact hz.symm
        | true => exact (ha _ _).symm
      | quantity q => exact nomatch q
      | partialOp p => exact nomatch p
    · intro r
      exact nomatch r
    · intro p
      exact nomatch p

/-- Even perfect primitive preservation cannot repair either endpoint's failed written Law. -/
theorem bad_endpoints :
    (record 1 1 id).rawPrimitivePreserves ∧ ¬ (record 1 0 id).admissible True ∧
      ¬ (record 0 1 id).admissible True ∧ ¬ (record 1 1 id).admissible True := by
  have bad : ¬ theory.Holds (integers 1) := fun h => Int.one_ne_zero ((lawful_iff 1).1 h)
  exact ⟨(preserves_iff 1 1 id).2 ⟨rfl, fun _ _ => rfl⟩, fun h => bad h.1,
    fun h => bad h.2.1, fun h => bad h.1⟩

/-- Both endpoints pass the Law while the constant-one state fails the nullary graph. -/
theorem bad_state : theory.Holds (integers 0) ∧
    ¬ (record 0 0 (fun _ => 1)).admissible True := by
  exact ⟨(lawful_iff 0).2 rfl, fun h =>
    Int.one_ne_zero (((preserves_iff _ _ _).1 h.2.2.1).1)⟩

/-- Multiplication by any integer defines an admissible raw change on the lawful endpoints. -/
theorem multiple_admissible (k : Int) : (record 0 0 (fun a => k * a)).admissible True :=
  ⟨(lawful_iff 0).2 rfl, (lawful_iff 0).2 rfl,
    (preserves_iff _ _ _).2 ⟨mul_zero k, fun a b => mul_add k a b⟩, trivial⟩

/-- The actual state component reads the recorded multiple at every integer. -/
theorem multiple_state (k a : Int) :
    (TotalModel.state ((record 0 0 (fun n => k * n)).actualChange
      (multiple_admissible k).1 (multiple_admissible k).2.1
      (multiple_admissible k).2.2.1)).hom.onSort () a = k * a :=
  RawNativeChange.actualChange_state_onSort _ _ _ _ _ _

/-- The lifting criterion supplies a model homomorphism with each prescribed integer multiple. -/
theorem multiple_lifts (k : Int) :
    ∃ h : (⟨integers 0, (lawful_iff 0).2 rfl⟩ : Model theory) ⟶
        (Interpretation.identity theory).pullback.obj ⟨integers 0, (lawful_iff 0).2 rfl⟩,
      ∀ s (a : Int), h.hom.onSort s a = k * a :=
  ((record 0 0 (fun n => k * n)).native_hom_iff _ _).1 (multiple_admissible k).2.2.1

/-- Zero collapses all states; doubling and zero send the test integer one to distinct values. -/
theorem zero_double :
    ¬ Function.Injective ((record 0 0 (fun _ => 0)).f ()) ∧
      (record 0 0 (fun n => 2 * n)).f () (1 : Int) ≠ (record 0 0 (fun _ => 0)).f () (1 : Int) := by
  constructor
  · intro h
    exact Int.one_ne_zero (@h (1 : Int) (0 : Int) rfl)
  · exact (by decide : (2 : Int) * 1 ≠ 0)

/-- No endpoint isomorphisms make the square from doubling to the zero state commute. -/
theorem no_double_zero_square (left right : integers 0 ≅ integers 0) :
    ¬ ∀ a : Int, right.hom.onSort () (2 * a) = (fun n : Int => 0 * n) (left.hom.onSort () a) := by
  intro square
  have cancel (a : Int) : right.inv.onSort () (right.hom.onSort () a) = a := by
    have e := congrArg (fun h : integers 0 ⟶ integers 0 => h.onSort () a) right.hom_inv_id
    exact e
  have same : right.hom.onSort () ((2 : Int) * 1) = right.hom.onSort () ((2 : Int) * 0) := by
    exact (square 1).trans ((@zero_mul Int _ (left.hom.onSort () (1 : Int))).trans
      ((@zero_mul Int _ (left.hom.onSort () (0 : Int))).symm.trans (square 0).symm))
  have impossible := (cancel _).symm.trans ((congrArg (right.inv.onSort ()) same).trans (cancel _))
  exact (by decide : (2 : Int) * 1 ≠ 2 * 0) impossible

/-- Source signature for Construction 7.5. One constant suffices to compare a literal translation
with a composite closed replacement. -/
def singletonSignature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The source leaves the value of its named constant unrestricted. -/
def sourceTheory : Theory.{0} := ⟨singletonSignature, Empty, fun n => nomatch n⟩

/-- Source structure for Construction 7.5. Choosing two for the unrestricted constant separates the
target literal one from its sum with itself in the preservation equation. -/
def sourceData : Structure singletonSignature where
  carrier _ := Int
  total _ _ := 2
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- Term for Construction 7.5. The nullary target symbol supplies both inputs of the composite
translation and a separate test of literal preservation. -/
def literal : Term signature [] () := Term.app (sig := signature) (.total false) (@Term.argsNil signature [])

/-- A genuinely composite closed replacement, adding the target constant to itself. -/
def twiceLiteral : Term signature [] () :=
  Term.app (sig := signature) (.total true) (literal.argsCons (literal.argsCons Term.argsNil))

/-- Target presentation for Construction 7.5. The written definedness Law supplies a totality
derivation for translating the source constant to the sum of two literals. -/
def targetTheory : Theory.{0} := ⟨signature, Unit, fun _ => ⟨[], .truth, twiceLiteral.defined⟩⟩

/-- The two replacement terms evaluate at one and two, respectively. -/
theorem translated_values (a : Assignment (integers 1).carrier []) :
    literal.Evaluates (integers 1) a (1 : Int) ∧ twiceLiteral.Evaluates (integers 1) a (2 : Int) := by
  have one : literal.Evaluates (integers 1) a (1 : Int) :=
    (Term.evaluates_app_at (sig := signature) (.total false) (@Term.argsNil signature [])
      (integers 1) a Assignment.empty (fun j => nomatch j) (1 : Int)).2
        (((integers 1).graph_total_iff false _ _).2 rfl)
  refine ⟨one, (Term.evaluates_app_at (sig := signature) (.total true) _ (integers 1) a
    (Assignment.cons (1 : Int) (Assignment.cons (1 : Int) Assignment.empty)) ?_ (2 : Int)).2
      (((integers 1).graph_total_iff true _ _).2 rfl)⟩
  intro s j
  cases j with
  | here => exact one
  | there j =>
    cases j with
    | here => exact one
    | there j => exact nomatch j

/-- The actual target satisfies the composite's written totality Law. -/
theorem translated_target_law : targetTheory.Holds (integers 1) := by
  intro name a _
  apply (Term.holds_defined _ _ _).2
  exact ⟨(2 : Int), (translated_values a).2⟩

/-- Build an interpretation from the replacement and its derivation of totality. -/
def replace (t : Term signature [] ()) (h : Derivation targetTheory .truth t.defined) :
    Interpretation sourceTheory targetTheory where
  onSort := id
  translation :=
    { operation := fun op => match op with
        | .total _ => t
        | .partialOp p => nomatch p
        | .quantity q => nomatch q
      relation := fun r => nomatch r
      partialDomain := fun p => nomatch p }
  total _ := h
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves n := nomatch n

/-- Use the target's written totality sequent to select the composite translation. -/
def compositeTranslation := replace twiceLiteral (.required (T := targetTheory) ())

/-- Obtain totality of the primitive constant from its declared total graph. -/
def directTranslation : Interpretation sourceTheory targetTheory :=
  replace ((Translation.identity signature).operation (.total false))
    ((Interpretation.identity targetTheory).total false)

/-- The composite translation produces an admissible actual change while the direct one fails. -/
theorem translation_matters :
    (⟨sourceData, integers 1, fun _ => id⟩ : RawNativeChange compositeTranslation).admissible True ∧
    ¬ (⟨sourceData, integers 1, fun _ => id⟩ : RawNativeChange directTranslation).rawPrimitivePreserves := by
  constructor
  · refine ⟨(fun n => nomatch n), translated_target_law, ⟨?_, ?_, ?_⟩, trivial⟩
    · intro op a y hy
      cases op with
      | total g =>
        obtain rfl := (sourceData.graph_total_iff g a y).1 hy
        exact (translated_values _).2
      | partialOp p => exact nomatch p
      | quantity q => exact nomatch q
    · intro r
      exact nomatch r
    · intro p
      exact nomatch p
  · intro hp
    let a : Assignment sourceData.carrier [] := Assignment.empty
    have e := hp.operation (.total ()) a (2 : Int) ((sourceData.graph_total_iff () a _).2 rfl)
    have b := (identity_graph (T := targetTheory) (integers 1) (.total false)
      (a.map (fun _ => (id : Int → Int))) (2 : Int)).1 e
    exact (by decide : (1 : Int) ≠ 2) (((integers 1).graph_total_iff false _ _).1 b)

end SHIGURE.ConstrainedChanges.NativeExamples
