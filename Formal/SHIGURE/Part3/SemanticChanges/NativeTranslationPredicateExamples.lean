import Formal.SHIGURE.Part3.SemanticChanges.NativeTranslationPrograms
import Formal.SHIGURE.Part3.SemanticChanges.WrittenComparisonEquations

/-!
# Fixed names and nullary replacement values

The two named sorts in the test model both have carrier Bool. The two named
constants can take different values. These independent choices test the name
and primitive clauses of Setting 7.1 on the native program interpreter.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.NativeCartesian.Examples

/-- Two nullary declarations land in the first of two named sorts. -/
def signature : Signature where
  SortType := Bool
  Total := Bool
  Partial := Empty
  Rel := Empty
  Quantity := Empty
  totalArity _ := ⟨[], false⟩
  partialArity := Empty.elim
  quantityArity := Empty.elim
  relInputs := Empty.elim

/-- The nullary constants carry no further required equations. -/
def theory : Theory := ⟨signature, Empty, Empty.elim⟩

/-- Both sorts have carrier Bool. The first constant has the chosen value and the second is true. -/
def model (first : Bool) : Model theory :=
  ⟨{ carrier := fun _ => Bool
     total := fun name _ => if (show Bool from name) then true else first
     relation := fun r => nomatch r
     partialDomain := fun p => nomatch p
     partialValue := fun p => nomatch p
     quantity := fun q => nomatch q }, fun law => nomatch law⟩

/-- A vocabulary of shared sort names with no shared operations. -/
private def sortVocabulary (K : Type) : Signature :=
  ⟨K, Empty, Empty, Empty, Empty, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

/-- Embed the chosen sort names into the test signature. -/
private def sortNames {K : Type} (f : K → Bool) : SignatureNames (sortVocabulary K) signature where
  onSort := f
  onTotal := Empty.elim
  onRel := Empty.elim
  onPartial := Empty.elim
  onQuantity := Empty.elim
  totalArity n := nomatch n
  relInputs n := nomatch n
  partialArity n := nomatch n
  quantityArity n := nomatch n

/-- A singleton common sort names the left false sort and an explicitly chosen right sort. -/
private def sharedName (right : Bool) : SharedSignature signature signature :=
  ⟨sortVocabulary Unit, sortNames (fun _ => false), sortNames (fun _ => right)⟩

/-- The identity interpretation fixes the matching name. The same carrier at another name cannot substitute for it. -/
theorem fixedName_and_equalCarrier :
    (sharedName false).FixesSorts (Interpretation.identity theory).onSort ∧
      ((rule theory).carrier (model false) false = (rule theory).carrier (model true) true) ∧
      ¬ (sharedName true).FixesSorts (Interpretation.identity theory).onSort := by
  refine ⟨fun _ => rfl, rfl, fun eq => Bool.false_ne_true (eq ())⟩

/-- Replace both constants by the second declared target constant. -/
private def replaceConstants (B : Model theory) : Model theory :=
  ⟨{ B.obj with total := fun _ => B.obj.total true }, fun law => nomatch law⟩

/-- Replacement keeps all carriers and carrier maps, even when it changes a nullary value. -/
private def replacement : (rule theory).Category ⥤ (rule theory).Category where
  obj B := replaceConstants B
  map f := ⟨f.val, {
    total _ := f.property.total true
    relation r := nomatch r
    partialOp p := nomatch p
    quantity q := nomatch q }⟩

/-- Both the object and morphism carrier clauses hold for this alternative functor. -/
theorem replacement_carrier_action :
    PullbackCarrierIdentification (rule theory) (rule theory) replacement id ∧
      ∀ {A B : (rule theory).Category} (f : A ⟶ B) (s : Bool), (replacement.map f).val s = f.val s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The original identity substitution as a typed native program. -/
private abbrev writtenIdentity := programs (Interpretation.identity theory)

/-- Evaluate the first constant using the written identity term in the independent target. -/
theorem identity_constant (first : Bool) (xs : Assignment (model first).obj.carrier []) :
    ((inputs theory theory id).diagram (evaluation theory) writtenIdentity (model first)).total false xs = first := by
  let i := Interpretation.identity theory
  let t := i.translation.operation (.total false)
  let ys := xs.mapSorts i.onSort
  have ev := Interpretation.evaluates_definedValue (model first).obj t ys
    ((i.total false).sound (model first).obj (model first).property ys True.intro)
  obtain ⟨a, _, graph⟩ := (Term.evaluates_app_iff (sig := theory.signature) (.total false)
    (fun j => .var (j.mapSorts id)) (model first).obj ys _).mp ev
  exact (((model first).obj.graph_total_iff false a _).mp graph).symm

/-- The identity on each Bool carrier is a semantic arrow into the functor using the other constant. -/
def intoReplacement :
    (show (rule theory).Category from model true) ⟶ replacement.obj (model false) :=
  ⟨fun _ => ↾id, {
    total n := by cases n <;> rfl
    quantity q := nomatch q
    partialOp p := nomatch p
    relation r := nomatch r }⟩

/-- Primitive pullback agreement rules out the alternative that passed both carrier checks. -/
theorem replacement_fails_agreement :
    ¬ Nonempty (PrimitivePullbackAgreement (r₀ := rule theory) (r₁ := rule theory) (σ := id)
      (D := inputs theory theory id) (L := language theory) (evaluation theory) replacement
      replacement_carrier_action.1 writtenIdentity) := by
  rintro ⟨h⟩
  have e := (h (model false)).total false
  have point := congrFun e Assignment.empty
  exact Bool.false_ne_true (point.trans (identity_constant false _)).symm

/-- All sorts here have freely chosen comparison symbols. -/
private def noShared : SharedSignature signature signature :=
  ⟨sortVocabulary Empty, sortNames Empty.elim, sortNames Empty.elim⟩

/-- The empty common signature fixes its named sorts. -/
private theorem names : noShared.FixesSorts id := fun a => nomatch a

/-- The common empty vocabulary gives the named agreement for every pair of independent models. -/
private theorem fixed : NamedFixedCarrierAgreement (rule theory) (rule theory) noShared :=
  fun _ _ a => nomatch a

/-- Choose identity functions on the common Bool carriers at the two endpoint models. -/
private def symbols : ReindexedSymbolData (rule theory) (rule theory) id noShared :=
  ⟨model true, model false, fun _ => ↾id⟩

/-- The written comparison equations reject identity carrier maps between the two different first constants. -/
theorem identity_symbols_fail_written_equations :
    ¬ WrittenComparisonEquations (rule theory) (rule theory) id noShared names fixed
      (inputs theory theory id) (evaluation theory) writtenIdentity symbols := by
  intro h
  have eq := h.1.total false
  have variableSort : false ∉ Set.range noShared.left.onSort := fun ⟨x, _⟩ => nomatch x
  have component := writtenComparisonComponent_variable (rule theory) (rule theory) id noShared
    names fixed symbols ⟨false, variableSort⟩
  change (rule theory).total (model true) false ≫
      writtenComparisonComponent (rule theory) (rule theory) id noShared names fixed symbols false = _ at eq
  rw [component] at eq
  have point := congrFun eq Assignment.empty
  exact Bool.false_ne_true (point.trans (identity_constant false _)).symm

/-- An admissible interpretation of the repeated sort reads its first coordinate at the first position. -/
theorem repeated_input_cannot_swap (D : WrittenInputComparison (rule theory) (rule theory) id) :
    ¬ ∀ a : Assignment (model false).obj.carrier [false, false],
      ((D.input [false, false] (model false).obj.carrier).hom a).head = a.tail.head := by
  intro swapped
  have e := swapped (.cons true (.cons false .empty))
  rw [WrittenInputComparison.identity_input] at e
  exact Bool.false_ne_true e.symm

end SHIGURE.SemanticChanges.NativeCartesian.Examples
