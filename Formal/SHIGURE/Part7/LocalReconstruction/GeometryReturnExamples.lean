import Formal.SHIGURE.Part7.LocalReconstruction.GeometryOverlapTransport

/-! # Return graphs and intersection names in Example 22.2b

## Implementation notes

The indiscrete preorder on two names has one arrow in each hom-set.
Passing to its skeleton would erase both the choice of return graph and
the distinction between two isomorphic intersection names. We keep the
names and test the object slot of the actual return tables.

Both preorders below use the same nonempty cover at `false`. Its pair
forces one rule entry. The other entries still participate in transport,
including triples away from the cover. On the discrete preorder the swap
remains a functor, and two valid rules can fail transport at a triple
whose pieces have no arrows to the specified base.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.Returns

/-- A two-name context for Example 22.2b with one arrow in each hom-set. -/
abbrev Arrow : Bool → Bool → Type := fun _ _ => Unit

/-- The unit and composition tables of the indiscrete preorder. -/
def composition : Composition Arrow := ⟨fun _ => (), fun _ _ => ()⟩

/-- The unique arrows satisfy all the category equations of Example 22.2b. -/
theorem lawful : composition.Valid :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The second candidate return graph interchanges the two names. -/
def swap : OnArrows Arrow Arrow := ⟨Bool.not, fun _ => ()⟩

/-- The two directions of refinement give the natural return for the swap. -/
theorem swap_undo : swap.Undo composition :=
  (OnArrows.undo_iff_thin _ _ (fun _ _ => inferInstanceAs (Subsingleton Unit))).mpr
    (fun _ => ⟨⟨()⟩, ⟨()⟩⟩)

/-- The same forward identity in Example 22.2b accepts both return functors. -/
theorem two_returns :
    OnArrows.Returns (OnArrows.identity Arrow) (OnArrows.identity Arrow) composition composition ∧
    OnArrows.Returns (OnArrows.identity Arrow) swap composition composition :=
  ⟨OnArrows.returns_id lawful,
    ⟨OnArrows.preserves_id _, ⟨fun _ => rfl, fun _ _ => rfl⟩, swap_undo, swap_undo⟩⟩

/-- The finite graph query at `(false, false)` distinguishes the two accepted returns. -/
theorem different_return_graphs :
    let read := (OnArrows.rows Arrow Arrow).assemble.symm
    (read (OnArrows.identity Arrow)).1.graph () false false ∧
      ¬ (read swap).1.graph () false false := by
  change (FunctionGraph.ofFun (id : Bool → Bool)).graph () false false ∧
    ¬ (FunctionGraph.ofFun Bool.not).graph () false false
  simp only [FunctionGraph.mem_iff, FunctionGraph.value_ofFun]
  exact ⟨rfl, Ne.symm Bool.false_ne_true⟩

/-- The differing query forces distinct backward tables for one forward identity. -/
theorem return_tables_ne :
    (OnArrows.rows Arrow Arrow).assemble.symm (OnArrows.identity Arrow) ≠
      (OnArrows.rows Arrow Arrow).assemble.symm swap := by
  intro h
  have p := different_return_graphs.1
  rw [h] at p
  exact different_return_graphs.2 p

variable {E : Bool → Bool → Type}

/-- A single patch with all vertices at the root and all faces equal to its identity. -/
def cover (s : Composition E) : Cover E where
  root := false
  Index := Unit
  piece _ := false
  pair _ _ := false
  triple _ _ _ := false
  inclusion _ := s.unit false
  left _ _ := s.unit false
  right _ _ := s.unit false
  first _ _ _ := s.unit false
  outer _ _ _ := s.unit false
  last _ _ _ := s.unit false

/-- Select the single patch and require the root itself to be visible. -/
def coverage (s : Composition E) : Coverage Bool E :=
  ⟨fun x n => n = x, fun x n => n = x, fun p => p = cover s⟩

/-- In either preorder the designated cover is inhabited and meets every visibility test. -/
theorem coverage_valid (s : Composition E) :
    (coverage s).chosen (cover s) ∧ Nonempty (cover s).Index ∧
    (coverage s).Valid s (fun _ => False) id := by
  refine ⟨rfl, ⟨()⟩, ?_⟩
  intro p hp
  change p = cover s at hp
  subst p
  refine ⟨?_, fun _ hn => Or.inl ⟨(), hn⟩, fun _ _ => rfl⟩
  constructor <;> intros <;> rfl

/-- The first overlap table always chooses the name of the designated pair. -/
def constantRule : Overlap.Rule Bool := fun _ => false

/-- The second table changes the answer when the base and both pieces are `true`. -/
def changedRule : Overlap.Rule Bool := fun t => t.1 && t.2.1 && t.2.2

/-- Exact disagreement of the two tables, including the input away from the cover. -/
theorem rules_ne_iff (t : Bool × Bool × Bool) :
    constantRule t ≠ changedRule t ↔ t = (true, true, true) := by
  obtain ⟨i, j, k⟩ := t
  cases i <;> cases j <;> cases k <;> decide

/-- Each candidate is a common refinement in the indiscrete preorder. Only the
pair equation constrains the choice of a name on the selected diagram. -/
theorem overlap_valid_iff (m : Overlap.Rule Bool) :
    Overlap.Valid (coverage composition) m ↔ m (false, false, false) = false := by
  refine ⟨fun h => (h.pair (cover composition) rfl () ()).symm, fun h => ?_⟩
  refine ⟨fun _ _ _ _ _ => ⟨⟨()⟩, ⟨()⟩, ⟨()⟩⟩, fun _ _ _ _ _ _ _ _ => ⟨()⟩,
    ?_, fun _ _ _ _ _ => ⟨()⟩⟩
  intro p hp
  change p = cover composition at hp
  subst p
  exact fun _ _ => h.symm

/-- Both rules satisfy all four overlap conditions for the very same selection. -/
theorem rules_valid :
    Overlap.Valid (coverage composition) constantRule ∧
    Overlap.Valid (coverage composition) changedRule :=
  ⟨(overlap_valid_iff _).mpr rfl, (overlap_valid_iff _).mpr rfl⟩

/-- The unique arrows compare even distinct intersection names by mutual refinement. -/
theorem linked (i j : Bool) : composition.Linked i j :=
  ⟨(), (), rfl, rfl⟩

/-- The identity transports the two rules by mutual refinement even though it
fails the equation on names at the exceptional input. -/
theorem transport_without_equality :
    let f := OnArrows.identity Arrow
    Overlap.Transport constantRule changedRule f f composition ∧
    ¬ ∀ b x y, f.obj (constantRule (b, x, y)) = changedRule (f.obj b, f.obj x, f.obj y) :=
  ⟨fun _ _ _ => linked _ _, fun h => (rules_ne_iff _).mpr rfl (h true true true)⟩

/-- Arrows in the discrete preorder retain equality of the original two names. -/
abbrev DiscreteArrow (i j : Bool) := PLift (i = j)

/-- The second composition table uses reflexivity and transitivity of equality. -/
def discrete : Composition DiscreteArrow :=
  ⟨fun _ => ⟨rfl⟩, fun x y => ⟨x.down.trans y.down⟩⟩

/-- Proof irrelevance gives the category laws for the discrete contexts. -/
theorem discrete_valid : discrete.Valid := by
  constructor <;> intros <;> exact Subsingleton.elim _ _

/-- Keep the same exchange of names on the discrete context table. -/
def discreteSwap : OnArrows DiscreteArrow DiscreteArrow :=
  ⟨Bool.not, fun a => ⟨congrArg Bool.not a.down⟩⟩

/-- The missing arrow at `false` prevents a natural return despite functoriality. -/
theorem discrete_swap_not_undo :
    discreteSwap.Preserves discrete discrete ∧ ¬ discreteSwap.Undo discrete := by
  constructor
  · constructor <;> intros <;> exact Subsingleton.elim _ _
  · rintro ⟨out, _⟩
    exact Bool.false_ne_true (out false).down

/-- With the forward identity fixed, the discrete return test detects the exchange. -/
theorem discrete_returns :
    OnArrows.Returns (OnArrows.identity DiscreteArrow) (OnArrows.identity DiscreteArrow)
      discrete discrete ∧
    ¬ OnArrows.Returns (OnArrows.identity DiscreteArrow) discreteSwap discrete discrete :=
  ⟨OnArrows.returns_id discrete_valid, fun h => discrete_swap_not_undo.2 h.left⟩

/-- Mutual refinement now detects equality, in particular at the two distinct names. -/
theorem discrete_not_linked : ¬ discrete.Linked false true := by
  rintro ⟨a, _⟩
  exact Bool.false_ne_true a.down

/-- For discrete contexts the only triples with two incoming arrows are diagonal. -/
theorem discrete_overlap_valid_iff (m : Overlap.Rule Bool) :
    Overlap.Valid (coverage discrete) m ↔ ∀ i, m (i, i, i) = i := by
  constructor
  · intro h i
    obtain ⟨a⟩ := (h.lower i i i (discrete.unit i) (discrete.unit i)).1
    exact a.down
  · intro h
    constructor
    · intro b x y hx hy
      rw [hx.down, hy.down, h]
      exact ⟨⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩
    · intro b x y z hx hy l _
      rw [hx.down, hy.down, h]
      exact ⟨⟨l.down.trans hx.down⟩⟩
    · intro p hp
      change p = cover discrete at hp
      subst p
      exact fun _ _ => (h false).symm
    · intro p hp
      change p = cover discrete at hp
      subst p
      exact fun _ _ _ => ⟨⟨h false⟩⟩

/-- Omitting the base from the conjunction changes only the triple `(false, true, true)`. -/
def pairRule : Overlap.Rule Bool := fun t => t.2.1 && t.2.2

/-- Two valid discrete rules fail transport by the identity at a triple outside
the diagram. The original rule still passes transport by that very identity. -/
theorem discrete_transport :
    let f := OnArrows.identity DiscreteArrow
    Overlap.Valid (coverage discrete) changedRule ∧
    Overlap.Valid (coverage discrete) pairRule ∧
    Overlap.Transport changedRule changedRule f f discrete ∧
    ¬ Overlap.Transport changedRule pairRule f f discrete :=
  ⟨(discrete_overlap_valid_iff _).mpr (by intro i; cases i <;> rfl),
    (discrete_overlap_valid_iff _).mpr (by intro i; cases i <;> rfl),
    Overlap.transport_id _ discrete_valid, fun h => discrete_not_linked (h false true true)⟩

end SHIGURE.Reconstruction.Geometry.Examples.Returns
