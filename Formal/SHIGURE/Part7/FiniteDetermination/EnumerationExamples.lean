import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationConditional
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationRestrictions

/-! # Necessary tests in the finite-carrier algorithm of Theorem 23.2

These examples use actual theories, worlds and the procedures of the
algorithm. The first two use the only possible carrier bijection, the
third uses the identity on two states with different selected witnesses,
and the fourth interchanges the names of two singleton sorts.

## Implementation notes

Small fixed carriers isolate the independent filters in Theorem 23.2. A test using
only cardinalities of carriers could neither see reversal of a directed predicate nor
detect that two singleton sorts have been exchanged.
-/

namespace SHIGURE.FiniteDetermination.Search.Examples

open CategoryTheory Observation Labeling

/-- Enumerate each unique element once to isolate the relation and domain tests. -/
private def unit : Enumeration Unit := ⟨[()], fun _ => .head _⟩

/-- An absent kind of primitive symbol contributes exactly the empty list. -/
private def empty : Enumeration Empty := ⟨[], fun x => nomatch x⟩

/-- The Boolean carrier permits a genuine exchange of two selected values. -/
private def two : Enumeration Bool := ⟨[false,true], fun x => by cases x <;> simp⟩

namespace OnePoint

/-- One unary predicate and one unary partial operation on a single sort. -/
def sig : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Unit
  Partial := Unit
  Quantity := Empty
  totalArity x := nomatch x
  relInputs _ := [()]
  partialArity _ := ⟨[()],()⟩
  quantityArity x := nomatch x

/-- No extra Laws constrain either domain bit. -/
def theory : Theory.{0} := ⟨sig,Empty,fun n => nomatch n⟩

/-- The listed carriers and an independently chosen witness of the same sort. -/
def frame (X : Type) : Frame sig :=
  ⟨fun _ => X, ∅, Unit, fun _ => X⟩

/-- Actual finite input for both the one-state and two-state versions. -/
def input {X : Type} [DecidableEq X] (states : Enumeration X) : Inventory theory where
  frame := frame X
  data := {
    carrier := fun _ => states
    carrierEq := fun _ => inferInstanceAs (DecidableEq X)
    total := empty
    totalEq := inferInstanceAs (DecidableEq Empty)
    relation := unit
    relationEq := inferInstanceAs (DecidableEq Unit)
    partialOp := unit
    partialOpEq := inferInstanceAs (DecidableEq Unit)
    quantity := empty
    quantityEq := inferInstanceAs (DecidableEq Empty)
    slot := unit
    slotEq := inferInstanceAs (DecidableEq Unit)
    value := fun _ => states }
  sorts := unit
  sortEq := inferInstanceAs (DecidableEq Unit)
  laws := empty

/-- The singleton type catalogue has only the identity interpretation. -/
def labels {X : Type} [DecidableEq X] (states : Enumeration X) :
    Labeling.{0} (Discrete Unit) where
  theory _ := theory
  input _ := input states
  word _ := Interpretation.identity theory
  word_id _ := rfl
  word_comp _ _ := (Category.id_comp (𝟙 theory)).symm

/-- An entry with independently chosen relation membership and domain bits. -/
def world {X : Type} [DecidableEq X] (states : Enumeration X) (r p : Bool) (z : X) :
    (input states).Lawful :=
  ⟨{ total := fun f => nomatch f
     relation := fun _ _ => r
     partialOp := fun _ x => if p then some (x .here) else none
     quantity := fun q => nomatch q
     slot := fun _ => z }, fun n => nomatch n⟩

/-- Constant false or true at the unique state, independently for the two bits. -/
def point (r p : Bool) := world unit r p ()

/-- The only possible underlying map. -/
def one : (input unit).State (input unit) (Interpretation.identity theory) := fun _ _ => ()

/-- Execute the primitive-preservation scan on the unique state map. -/
def failures (a b : (input unit).Lawful) : List Check :=
  ((input unit).preservation (input unit) (Interpretation.identity theory) a.val b.val).failures one

/-- Both tables with the relation empty pass the forward test. -/
theorem empty_passes : failures (point false false) (point false false) = [] := rfl

/-- From the empty to the full relation, preservation succeeds. -/
theorem relation_forward : failures (point false false) (point true false) = [] := rfl

/-- The same bijection in reverse violates the original relation. -/
theorem relation_reverse : failures (point true false) (point false false) = [.relation] := rfl

/-- A larger domain is permitted for a forward map. -/
theorem domain_forward : failures (point false false) (point false true) = [] := rfl

/-- Neither the defined output nor its domain can be preserved in reverse. -/
theorem domain_reverse :
    failures (point false true) (point false false) = [.operation,.domain] := rfl

/-- The identity is the sole type correspondence in the directed examples. -/
private def same := 𝟙 (Discrete.mk ())

/-- Exhaustion of the inverse and forward state tables still leaves just one possible pair. -/
theorem unique_pair (p : (labels unit).Pair same) : p = (one,one) := by
  apply Prod.ext <;> funext s x <;> rfl

/-- Even with a genuine inverse state function, the relation test rules out all comparisons. -/
theorem no_relation_iso :
    IsEmpty ((labels unit).Isos same (point false false) (point true false)) := by
  refine ⟨fun p => ?_⟩
  have h := (((labels unit).isoScan same (point false false) (point true false)).correct
    p.val).mpr p.property
  rw [unique_pair p.val] at h
  exact (List.cons_ne_nil (α := Check) .relation []) h

/-- The same exhaustive rejection applies to the definedness discrepancy. -/
theorem no_domain_iso :
    IsEmpty ((labels unit).Isos same (point false false) (point false true)) := by
  refine ⟨fun p => ?_⟩
  have h := (((labels unit).isoScan same (point false false) (point false true)).correct
    p.val).mpr p.property
  rw [unique_pair p.val] at h
  exact (List.cons_ne_nil (α := Check) .operation [.domain]) h

/-- The log for the relation discrepancy can be replayed against the exhaustive input. -/
theorem replay_relation :
    let s := (labels unit).isoScan same (point false false) (point true false)
    let l := (labels unit).pairs same
    s.replay l (s.log l) = true :=
  (Scan.replay_log _ _).mpr (fun ⟨x,h⟩ => no_relation_iso.false ⟨x,h⟩)

/-- The two-state models differ only in the external chosen witness. -/
def marked (b : Bool) := world two false false b

/-- Primitive preservation and the inverse tests pass before consulting witnesses. -/
theorem marked_identity :
    ((labels two).isoScan same (marked false) (marked true)).failures
      (fun _ x => x, fun _ x => x) = [] := rfl

/-- Add the actual witness correspondence check to the same structural comparisons. -/
def witness (a b : Bool) : Scan (fun p : (labels two).Pair same =>
    p.1 () ((marked a).val.slot ()) = (marked b).val.slot ()) :=
  ((Procedure.selected a b).scan .witness).onInput (fun p : (labels two).Pair same => p.1 ())

/-- The identity preserves the selected value in the original record. -/
theorem marked_passes :
    (witness false false).failures (fun _ x => x,fun _ x => x) = [] := rfl

/-- With the two witnesses different, the otherwise valid comparison is rejected. -/
theorem marked_fails :
    (witness false true).failures (fun _ x => x,fun _ x => x) = [.witness] := rfl

end OnePoint

namespace SortSwap

/-- Two sorts and no symbols. All interpretations here are exactly their sort maps. -/
def sig : Signature.{0} where
  SortType := Bool
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity x := nomatch x
  relInputs x := nomatch x
  partialArity x := nomatch x
  quantityArity x := nomatch x

/-- The bare two-sort theory. -/
def theory : Theory.{0} := ⟨sig, Empty, fun n => nomatch n⟩

/-- The singleton at each sort still keeps its sort label. -/
def input : Inventory theory where
  frame := ⟨fun _ => Unit, ∅, Empty, fun _ => Empty⟩
  data := {
    carrier := fun _ => unit
    carrierEq := fun _ => inferInstanceAs (DecidableEq Unit)
    total := empty
    totalEq := inferInstanceAs (DecidableEq Empty)
    relation := empty
    relationEq := inferInstanceAs (DecidableEq Empty)
    partialOp := empty
    partialOpEq := inferInstanceAs (DecidableEq Empty)
    quantity := empty
    quantityEq := inferInstanceAs (DecidableEq Empty)
    slot := empty
    slotEq := inferInstanceAs (DecidableEq Empty)
    value := fun x => nomatch x }
  sorts := two
  sortEq := inferInstanceAs (DecidableEq Bool)
  laws := empty

/-- The single type has the identity and the sort exchange as its two comparisons. -/
inductive Name
  | star
  deriving DecidableEq

/-- The two possible sort permutations compose by exclusive disjunction. -/
instance : Groupoid Name where
  Hom _ _ := Bool
  id _ := false
  comp := xor
  inv := id
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl
  inv_comp f := by cases f <;> rfl
  comp_inv f := by cases f <;> rfl

/-- Both candidate theory comparisons are listed. -/
def catalogue : Catalogue Name where
  types := ⟨[.star],by intro x; cases x; exact .head _⟩
  typeEq := inferInstance
  comparisons _ _ := two
  equal _ _ := inferInstanceAs (DecidableEq Bool)

/-- The two sort permutations as actual interpretations. -/
def perm (b : Bool) : Interpretation theory theory where
  onSort s := xor b s
  translation := {
    operation := fun
      | .total t => nomatch t
      | .partialOp p => nomatch p
      | .quantity q => nomatch q
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p }
  total t := nomatch t
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves n := nomatch n

/-- For the empty signature the only component of Chapter 7 interpretation equality is the
sort map. -/
private theorem perm_eq {u v : Interpretation theory theory} (h : u.onSort = v.onSort) :
    Theory.ofInterpretation u = Theory.ofInterpretation v := by
  apply (Theory.ofInterpretation_eq_iff u v).mpr
  refine ⟨h,?_,?_,?_⟩
  · intro op
    cases op with
    | total f => exact nomatch f
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
  · intro r; exact nomatch r
  · intro p; exact nomatch p

/-- The family of theory isomorphisms respects the original quotient-category composition. -/
def labels : Labeling.{0} Name where
  theory _ := theory
  input _ := input
  word g := perm g
  word_id _ := by
    rw [← Theory.ofInterpretation_id]
    apply perm_eq
    funext s
    cases s <;> rfl
  word_comp f g := by
    rw [Theory.ofInterpretation_comp]
    apply perm_eq
    funext s
    cases f <;> cases g <;> cases s <;> rfl

/-- Distinct permutations give distinct theory morphisms despite their trivial state entries. -/
theorem perm_injective : Function.Injective (fun b => Theory.ofInterpretation (perm b)) := by
  intro b c h
  have e := congrFun ((Theory.ofInterpretation_eq_iff _ _).mp h).onSort_eq false
  change xor b false = xor c false at e
  simpa using e

/-- The effective equality procedure for this type groupoid. -/
def eqTest : TheoryEquality labels where
  test f g := @decide _ (inferInstanceAs (DecidableEq Bool) f g)
  correct _ _ f g :=
    (@decide_eq_true_iff _ (inferInstanceAs (DecidableEq Bool) f g)).trans
      perm_injective.eq_iff.symm

/-- A genuine native model with singleton carriers in both sorts. -/
def node : labels.Node :=
  ⟨.star,
    { total := fun f => nomatch f
      relation := fun r => nomatch r
      partialOp := fun p => nomatch p
      quantity := fun q => nomatch q
      slot := fun s => nomatch s },fun n => nomatch n⟩

/-- The sort swap with the identity on every untagged component. -/
def swap : Node.Arrow node node :=
  ⟨true, (fun _ x => x, fun _ x => x),
    ((labels.isoScan (i := .star) (j := .star) true node.value node.value).correct _).mp rfl⟩

/-- The primitive components alone cannot distinguish these comparisons. -/
theorem state_identity (s : Bool) (x : Unit) : swap.2.val.1 s x = x := rfl

/-- The corresponding theory isomorphism is not the identity isomorphism. -/
theorem swap_ne_id : (Node.realize swap).hom.base ≠ 𝟙 theory := by
  intro h
  exact (Ne.symm Bool.false_ne_true) (perm_injective ((Node.realize_base swap).symm.trans
    (h.trans (labels.word_id .star).symm)))

/-- Two copies of the same fixed identification. -/
def fixed : Conditional (𝟭 labels.Node) node := ⟨node,Node.identity node⟩

/-- The identity preserves the fixed equation including its theory part. -/
theorem fixed_identity :
    (fixed.inspect fixed eqTest).failures (Node.identity node) = [] :=
  rfl

/-- The failing theory component is explicitly present in the comparison log. -/
theorem fixed_swap_fails :
    Check.fixedTheory ∈ (fixed.inspect fixed eqTest).failures swap :=
  .head _

/-- No semantic comparison in the fixed two-fiber can represent this map. -/
theorem no_fixed_swap : ¬ fixed.fixed fixed swap := by
  intro h
  have e := ((fixed.inspect fixed eqTest).correct _).mpr h
  have m := fixed_swap_fails
  rw [e] at m
  contradiction

end SortSwap

end SHIGURE.FiniteDetermination.Search.Examples
