import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasChanges
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationAliasDiagrams
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationDiagramExamples

/-! # Selected slots and witness names under carrier transport in Theorem 23.2

## Implementation notes

When parameter or witness values are tuples of states, the sort bijections
determine the transport of each coordinate. Use these same bijections on
slots, selected values and witness correspondences. On the two-state model
the transposition moves a chosen value. A singleton carrier could never
detect a forgotten renaming. Independent checks of the two value coordinates
and the correspondence separate these three possible failures.
-/

universe u v w

namespace SHIGURE.FiniteDetermination.Search.Alias

open CategoryTheory Observation

section Products

variable {S : Type u} {X Y : S → Type u}
variable (e : ∀ s, X s ≃ Y s) {J : Type v} {K : Type w}

/-- Rename any product of state sorts, including repeated sorts in a finite
parameter or witness record of §23.1. No enumeration of values is needed here. -/
def coordinates (a : J → S) : (∀ j, X (a j)) ≃ (∀ j, Y (a j)) :=
  Equiv.piCongrRight fun j => e (a j)

/-- The component of the product renaming uses just the given sort bijection. -/
theorem coordinates_apply (a : J → S) (x : ∀ j, X (a j)) (j : J) :
    coordinates e a x j = e (a j) (x j) := rfl

/-- Product-valued parameters, selected values and names all move with the
sorts. This is the witness comparison formula of §23.1 in these coordinates. -/
theorem product_witness (a : J → S) (b : K → S)
    {x y : Choice (fun _ : ∀ j, X (a j) => ∀ k, X (b k))}
    (f : x ⟶ y) (z : ∀ k, X (b k)) :
    witnessNames (witnessEquiv (W' := fun _ => ∀ k, Y (b k))
      (coordinates e a) (fun _ => coordinates e b) x y f) (coordinates e b z) =
        coordinates e b (witnessNames f z) :=
  witness_apply _ _ _ _

variable {σ : Signature.{u}} {A B : σ.SortType → Type u}

/-- For slots naming states of given sorts, construct the full alias of
Theorem 23.2 directly from the carrier bijections and common fixed sorts. -/
def stateSlots (r : ∀ s, A s ≃ B s) (fixed : Set σ.SortType)
    {N : Type u} (a : N → σ.SortType) :
    Alias (σ := σ) ⟨A,fixed,N,fun i => A (a i)⟩ ⟨B,fixed,N,fun i => B (a i)⟩ :=
  ⟨r,rfl,coordinates r a⟩

/-- Every slot of the moved world uses exactly the state transport of its sort. -/
theorem state_slot (r : ∀ s, A s ≃ B s) (fixed : Set σ.SortType)
    {N : Type u} (a : N → σ.SortType)
    (x : World (σ := σ) ⟨A,fixed,N,fun i => A (a i)⟩) (i : N) :
    ((stateSlots r fixed a).move x).slot i = r (a i) (x.slot i) := rfl

end Products

namespace Examples

open Search.Examples Executions PredicateExamples Labeling

/-- The nontrivial underlying sort permutation used at every occurrence of the state. -/
def exchange : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

/-- Move the selected slot of the actual two-state signature by that sort permutation. -/
def permutation : Alias (OnePoint.frame Bool) (OnePoint.frame Bool) :=
  stateSlots (σ := OnePoint.sig) (A := fun _ => Bool) (B := fun _ => Bool)
    (fun _ => exchange) ∅ (fun _ : Unit => ())

/-- The alternate labels keep the theory, words and available states of the loop input. -/
def names : Carriers pairLabels := ⟨pairLabels.input,fun _ => permutation⟩

/-- The first coordinate is a parameter and the second is the selected state.
The independent raw correspondences act on the two witness names. -/
def labels (_ : Bool × Bool) := Bool

/-- Use the very same state permutation on the two components of a selected record. -/
def values : (Bool × Bool) ≃ (Bool × Bool) :=
  Equiv.prodCongr (permutation.sort ()) (permutation.sort ())

/-- Each chosen record carries the same two state names for possible correspondences. -/
def witness (a : Bool × Bool) : labels a ≃ labels (values a) := permutation.sort ()

/-- The transposition changes the recorded slot, parameter and selected name,
while identity transport keeps the original choice. -/
theorem moved_selection :
    let x : Choice labels := ⟨true,false⟩
    let y := choicesEquiv (W' := labels) values x
    (permutation.move (OnePoint.marked false).val).slot () = y.value.2 ∧
      y.value = (false,true) ∧ witness x.value false = y.value.2 ∧
      y.value ≠ (choicesEquiv (W' := labels) (Equiv.refl _) x).value ∧
      witness x.value false ≠ (Equiv.refl Bool) false :=
  ⟨rfl,rfl,rfl,fun h => Bool.false_ne_true (congrArg Prod.fst h),
    fun h => Bool.false_ne_true h.symm⟩

/-- Compare two Boolean readings on the actual candidate supplied to a §23.1 procedure. -/
private def agree {A : Type} (f g : A → Bool) : Procedure A :=
  ⟨fun x => f x = g x,fun x => decide (f x = g x),fun _ => decide_eq_true_iff⟩

/-- Require the selected value to equal the slot and the parameter to be its
complement. Every comparison must preserve the parameter and carry the selection. -/
def tests {A : Type} [Groupoid.{0} A] (slot : A → Bool) : Restrictions A (Choice labels) where
  objects := ⟨agree (fun p => slot p.1) (fun p => p.2.value.2),
    agree (fun p => !(slot p.1)) (fun p => p.2.value.1)⟩
  compare x y := ⟨Procedure.free _,agree (fun _ => x.2.value.1) (fun _ => y.2.value.1),
    agree (fun f => witnessNames f.2 x.2.value.2) (fun _ => y.2.value.2)⟩
  refl _ := ⟨True.intro,rfl,rfl⟩
  trans {x y z} _ _ _ f g hf hg := by
    have a : x.2.value.1 = y.2.value.1 := hf.2.1
    have b : witnessNames f.2 x.2.value.2 = y.2.value.2 := hf.2.2
    refine ⟨True.intro,a.trans hg.2.1,?_⟩
    change witnessNames g.2 (witnessNames f.2 x.2.value.2) = z.2.value.2
    rw [b]
    exact hg.2.2
  symm {x y} _ _ f h := by
    have a : x.2.value.1 = y.2.value.1 := h.2.1
    have b : witnessNames f.2 x.2.value.2 = y.2.value.2 := h.2.2
    exact ⟨True.intro,a.symm,(witnessNames f.2).symm_apply_eq.mpr b.symm⟩

/-- Apply the tests to the recorded source of a change with a fixed source endpoint. -/
def changes := tests (fun x : Conditional (actions.atSide .source) (action id).source =>
  x.step.raw.a.slot ())

/-- An actual fixed change with its selected state and independent parameter. -/
def first : changes.Record :=
  ⟨(⟨action id,Node.identity (action id).source⟩,⟨true,false⟩),rfl,rfl⟩

/-- Once the two original readings are known, omitting either renaming makes
the corresponding procedure reject the same underlying model. -/
private theorem omitted_name {A : Type} [Groupoid.{0} A] (slot : A → Bool) (x : A)
    (h : (tests slot).objects.valid (x,⟨true,false⟩)) :
    ¬ (tests slot).objects.valid (x,⟨values.symm (false,false)⟩) ∧
    ¬ (tests slot).objects.valid (x,⟨values.symm (true,true)⟩) := by
  have s : slot x = false := h.1
  have a : (!slot x) = true := h.2
  exact ⟨fun p => Bool.false_ne_true (s.symm.trans p.1),
    fun p => Bool.false_ne_true (a.symm.trans p.2).symm⟩

/-- The joint transport succeeds. Leaving either the selected value or the
parameter at its old name fails its own test on the same native change. -/
theorem change_selection :
    let p := names.changeRecords names changes values labels first
    p.val.1.1.2.1.val.slot () = true ∧ p.val.2.value = (false,true) ∧
    changes.objects.valid (first.data.1,(choicesEquiv (W := labels) values).symm p.val.2) ∧
    ¬ changes.objects.valid (first.data.1,⟨values.symm (false,false)⟩) ∧
    ¬ changes.objects.valid (first.data.1,⟨values.symm (true,true)⟩) :=
  ⟨rfl,rfl,first.valid,omitted_name
    (fun z : Conditional (actions.atSide .source) (action id).source => z.step.raw.a.slot ())
    first.data.1 first.valid⟩

/-- Apply the same tests to a completion with a fixed generating loop. -/
def diagrams := tests (fun x : specified.Solution => (x.raw.ambient.raw.world root).slot ())

/-- The identity loop carries the same selected name at the fixed vertex. -/
def second : diagrams.Record := ⟨(DiagramExamples.completion,⟨true,false⟩),rfl,rfl⟩

/-- Both the fixed input and the arbitrary ambient assignment move with the selected
parameter and witness in the actual renamed completion. -/
theorem diagram_selection :
    let p := names.completionRecords names diagrams values labels second
    (names.node (specified.values.node root)).value.val.slot () = true ∧
      (p.val.1.1.1.value root).val.slot () = true ∧ p.val.2.value = (false,true) :=
  ⟨rfl,rfl,rfl⟩

/-- The actual identity comparison fixes the renamed selected witness. Replacing
its witness bijection by the transposition fails the transported comparison test. -/
theorem diagram_correspondence :
    let p := names.completionHom names diagrams values witness second second (𝟙 second)
    let f := (names.completionSquares names second.data.1 second.data.1).symm p.val.1
    let b := witnessEquiv values witness second.data.2 second.data.2
    witnessNames p.val.2 true = true ∧
    (diagrams.compare second.data second.data).valid (f,b.symm p.val.2) ∧
    ¬ (diagrams.compare second.data second.data).valid (f,b.symm exchange) := by
  let p := names.completionHom names diagrams values witness second second (𝟙 second)
  exact ⟨rfl,p.property,fun h => Bool.false_ne_true h.2.2.symm⟩

end Examples
end SHIGURE.FiniteDetermination.Search.Alias
