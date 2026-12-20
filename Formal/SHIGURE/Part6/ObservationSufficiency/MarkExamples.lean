import Formal.SHIGURE.Part6.ObservationSufficiency.Readouts

/-! # Empty or nonconstant sets of marks

Construction 20.1 on a single partial primitive. The same operation
symbol tests a defined state, a missing state and an empty carrier.
-/

namespace SHIGURE.Query.Marks

/-- A signature for the partial operation in §20.1. -/
def signature : Signature.{0} where
  SortType := Unit
  Total := Empty
  Rel := Empty
  Partial := Unit
  Quantity := Empty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity _ := ⟨[()], ()⟩
  quantityArity q := nomatch q

/-- The primitive returns its input on the allowed set. -/
def model (X : Type) (M : Set X) : Structure signature where
  carrier _ := X
  total f := nomatch f
  relation r := nomatch r
  partialDomain _ := {xs | xs .here ∈ M}
  partialValue _ xs := xs.val .here
  quantity q := nomatch q

/-- A nonempty word whose actual domain can be empty. -/
def word : OperationWord signature () () := OperationWord.nil.snoc (.partialOp ()) rfl

/-- At a prescribed state the graph tests membership and returns that state. -/
theorem graph_iff (X : Type) (M : Set X) (x y : X) :
    word.Evaluates (model X M) x y ↔ x ∈ M ∧ x = y := by
  rw [word, OperationWord.evaluates_snoc_iff]
  constructor
  · rintro ⟨z, he, hg⟩
    obtain rfl := (OperationWord.evaluates_nil_iff _ _ _).mp he
    obtain ⟨h, hx⟩ := ((model X M).graph_partial_iff () _ _).mp hg
    exact ⟨h, hx⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨x, (OperationWord.evaluates_nil_iff _ _ _).mpr rfl,
      ((model X M).graph_partial_iff () _ _).mpr ⟨hm, rfl⟩⟩

/-- The term is defined at precisely the marked states. -/
theorem domain_eq (X : Type) (M : Set X) : word.domain (model X M) = M := by
  apply Set.ext
  intro x
  change (∃ y : X, word.Evaluates (model X M) x y) ↔ x ∈ M
  simp only [graph_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨x, h, rfl⟩⟩

/-- Having a state does not imply having an available mark for a partial word. -/
theorem no_mark : Nonempty (Unit : Type) ∧ ¬ Nonempty (word.domain (model Unit ∅)) := by
  refine ⟨⟨()⟩, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  rw [domain_eq] at hx
  exact hx

/-- Empty states and target allow the marked query, but the single model
itself cannot be sent into the empty target. -/
theorem empty_target :
    Nonempty (word.domain (model Empty ∅) → Empty) ∧ ¬ Nonempty (Unit → Empty) :=
  ⟨⟨fun x => x.val⟩, fun ⟨g⟩ => nomatch g ()⟩

/-- Both Boolean states are legal inputs to the total instance. -/
def point (x : Bool) : word.domain (model Bool Set.univ) :=
  ⟨x, (word.mem_domain_iff _ _).mpr ⟨x, (graph_iff Bool Set.univ _ _).mpr ⟨Set.mem_univ _, rfl⟩⟩⟩

/-- The same primitive admits forgetting for a constant observation, and
fails for the identity observation. -/
theorem forget_contrast :
    (∃! b, Unmarked (readWord word (model Bool Set.univ) (fun _ => false)) b) ∧
    ¬ ∃ b, Unmarked (readWord word (model Bool Set.univ) id) b := by
  refine ⟨(unmarked_iff _).mpr ⟨⟨point true⟩, fun _ _ => rfl⟩, ?_⟩
  have h (x : Bool) : readWord word (model Bool Set.univ) id (point x) = x :=
    readWord_eq id ((graph_iff Bool Set.univ x x).mpr ⟨Set.mem_univ _, rfl⟩)
  rintro ⟨b, -, hb⟩
  exact Bool.false_ne_true ((h false).symm.trans
    ((hb (point false)).trans ((hb (point true)).symm.trans (h true))))

end SHIGURE.Query.Marks
