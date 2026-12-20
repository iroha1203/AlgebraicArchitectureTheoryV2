import Formal.SHIGURE.Part6.ObservationSufficiency.MarkedTerms
import Mathlib.Algebra.Group.End
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Logic.Equiv.Basic

/-! # Simultaneous interchange of two marked inputs

The two input sorts are distinct. The only operation takes both and is
defined precisely on the diagonal. Interchanging the two labels in both
sorts at once fixes no input pair but allows a common result.

## Implementation notes

The one-object groupoid of permutations records actual automorphisms of
this structure. There is no product sort in the signature. In particular
a natural input section would have to fix each of the two coordinates.
-/

open CategoryTheory
namespace SHIGURE.Query.Diagonal

/-- Two input sorts and one output sort. -/
def signature : Signature.{0} where
  SortType := Option Bool
  Total := Empty
  Partial := Unit
  Rel := Empty
  Quantity := Empty
  totalArity x := nomatch x
  partialArity _ := ⟨[some false, some true], none⟩
  relInputs x := nomatch x
  quantityArity x := nomatch x

/-- The finite input context, with one variable of each input sort. -/
abbrev context : List signature.SortType := [some false, some true]

/-- The partial operation is defined when the two labels agree. -/
def model : Structure signature where
  carrier := fun (s : Option Bool) => match s with
    | some _ => Bool
    | none => Unit
  total f := nomatch f
  relation r := nomatch r
  partialDomain _ := {x | x .here = x (.there .here)}
  partialValue _ _ := ()
  quantity q := nomatch q

/-- Both input labels are acted on by the same permutation. -/
def permute (g : Equiv.Perm Bool) : StructureMap model model where
  onSort := fun (s : Option Bool) => match s with
    | some _ => g
    | none => id
  total_comm f := nomatch f
  relation_mem r := nomatch r
  partial_mem _ _ h := congrArg g h
  partial_comm _ _ := rfl
  quantity_comm q := nomatch q

/-- A family with all simultaneous label changes. -/
def family : SingleObj (Equiv.Perm Bool) ⥤ Structure signature where
  obj _ := model
  map g := permute g
  map_id _ := by
    apply StructureMap.ext
    intro s x
    cases s <;> rfl
  map_comp _ _ := by
    apply StructureMap.ext
    intro s x
    cases s <;> rfl

/-- A term applying the primitive to both arguments. -/
def diagonal : Term signature context none :=
  .app (.partialOp ()) (fun i => .var i)

/-- Membership in the actual term domain is equality of the input labels. -/
theorem domain_iff (x : Assignment model.carrier context) :
    x ∈ diagonal.domain model ↔ x .here = x (.there .here) := by
  have h (y : Unit) : diagonal.Evaluates model x y ↔ x .here = x (.there .here) := by
    change (Term.app (sig := signature) (.partialOp ()) (fun i => Term.var i)).Evaluates _ _ _ ↔ _
    rw [Term.evaluates_app_at (sig := signature) (.partialOp ()) (fun i => Term.var i)
      model x x (fun _ => rfl) y, Structure.graph_partial_iff]
    exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, (show (() : Unit) = y from Subsingleton.elim _ _)⟩⟩
  change (∃ y : Unit, diagonal.Evaluates model x y) ↔ _
  exact ⟨fun ⟨y, hy⟩ => (h y).mp hy, fun hx => ⟨(), (h ()).mpr hx⟩⟩

/-- Even without the domain restriction there is no natural input. -/
theorem no_input : ¬ Nonempty (tuples family context).sections := by
  rintro ⟨x⟩
  let i := SingleObj.star (Equiv.Perm Bool)
  let g : i ⟶ i := Equiv.swap false true
  have fixed := congrArg (fun e : Assignment model.carrier context => e .here) (x.property g)
  have none (b : Bool) : Equiv.swap false true b ≠ b := by
    cases b <;> decide
  exact none ((show Assignment model.carrier context from x.val i) .here) fixed

/-- The first diagonal pair is an available mark at each input. -/
def point (i : SingleObj (Equiv.Perm Bool)) : (termDomain family diagonal).obj i :=
  ⟨Assignment.cons false (Assignment.cons false Assignment.empty), (domain_iff _).mpr rfl⟩

/-- Read the actual result without modifying it. -/
def reading : states family none ⟶ (Functor.const _).obj Unit where
  app _ := id
  naturality _ _ _ := rfl

/-- No section of input states is needed to return the common result. -/
theorem common_reading :
    ∃ s : ((Functor.const (SingleObj (Equiv.Perm Bool))).obj Unit).sections,
      ∀ i x, s.val i = (markedTerm diagonal (A := family) le_rfl reading).app i x := by
  have inh (i) : Nonempty ((termDomain family diagonal).obj i) := ⟨point i⟩
  have same : ∀ i x y, (markedTerm diagonal (A := family) le_rfl reading).app i x =
      (markedTerm diagonal (A := family) le_rfl reading).app i y :=
    fun _ _ _ => @Subsingleton.elim Unit _ _ _
  exact ⟨forgetTuple diagonal le_rfl reading inh same,
    forgetTuple_apply diagonal le_rfl reading inh same⟩

end SHIGURE.Query.Diagonal
