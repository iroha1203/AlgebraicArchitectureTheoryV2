import Formal.SHIGURE.Part6.PartialPresentations.LocalCoverage

/-! # An existential counterexample repaired by a new element (Example 18.15)

## Implementation notes

The small carrier is Unit and the point a is embedded as false. The two
directions of the off-diagonal relation give the pair (a,b) and its
reverse. Add two unary references that do not occur in the Law. Identity
and the constant a have the same restriction but different coverage.
-/

namespace SHIGURE.Observation.ExternalWitness

/-- The relation of Example 18.15 and two references. -/
abbrev sig : Signature.{0} where
  SortType := Unit
  Total := Bool
  Rel := Unit
  Partial := Empty
  Quantity := Empty
  totalArity := fun _ => ⟨[()], ()⟩
  relInputs := fun _ => [(), ()]
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- No edge at the unique old point. -/
abbrev small : Structure sig where
  carrier _ := Unit
  total _ _ := ()
  relation _ := ∅
  partialDomain := fun x => nomatch x
  partialValue := fun x => nomatch x
  quantity := fun x => nomatch x

/-- The two-element structure with both directed edges and no loops. -/
abbrev large : Structure sig where
  carrier _ := Bool
  total f x := if f then x .here else false
  relation _ := {x | x .here ≠ x (.there .here)}
  partialDomain := fun x => nomatch x
  partialValue := fun x => nomatch x
  quantity := fun x => nomatch x

/-- The singleton includes as a full substructure. -/
def inclusion : FullEmbedding ∅ small large where
  hom := {
    onSort := fun _ _ => false
    total_comm := by intro f x; cases f <;> rfl
    relation_mem := fun _ _ h => False.elim h
    partial_mem := fun p => nomatch p
    partial_comm := fun p => nomatch p
    quantity_comm := fun q => nomatch q }
  injective := fun _ _ _ _ => Subsingleton.elim _ _
  same := fun _ h => h.elim
  fixes := fun _ h => h.elim
  relations := fun _ _ h => (h rfl).elim
  domains := fun p => nomatch p

/-- The existential binder puts y before x in the context. -/
def edge : Atomic sig [(), ()] :=
  .rel () (Renaming.cons (.there .here) (Renaming.cons .here (fun {t} (i : Var ([] : List sig.SortType) t) => nomatch i)))

/-- Every point is required to have an outgoing edge. -/
def law : Law sig := ⟨[()], .truth, .ex (.atom edge)⟩

/-- The old point has no witness in the small structure. -/
theorem fails : ¬ law.Holds small := by
  intro h
  obtain ⟨y, hy⟩ := (law.holds_iff small).mp h (.cons () .empty) trivial
  exact hy

/-- Exchanging the two points supplies a witness at every input. -/
theorem holds : law.Holds large := by
  apply (law.holds_iff large).mpr
  intro γ _
  refine ⟨!(γ .here), ?_⟩
  change γ .here ≠ !(γ .here)
  cases γ .here <;> decide

/-- Use identity when true and the constant a otherwise. -/
def ref (f : Bool) : Reference sig () := ⟨.total f, rfl⟩

/-- The identity fiber at a has no unknown input. -/
theorem covered : inclusion.Local (ref true) Set.univ := by
  intro x hx
  obtain ⟨_, ⟨y, _, rfl⟩, hg⟩ := (Reference.mem_fiber _ _ _ _).mp hx
  exact ⟨y, ((large.graph_total_iff true _ _).mp hg).symm⟩

/-- The constant reference reaches a at the new point too. -/
theorem uncovered : ¬ inclusion.Local (ref false) Set.univ := by
  intro h
  have hb : true ∈ (ref false).fiber large (inclusion.hom.onSort _ '' Set.univ) :=
    ⟨false, ⟨(), trivial, rfl⟩, (large.graph_total_iff false _ _).mpr rfl⟩
  obtain ⟨_, he⟩ := h hb
  exact Bool.false_ne_true he

end SHIGURE.Observation.ExternalWitness
