import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLawMaps

/-! # Law indices and signature comparisons in Example 22.2b

## Implementation notes

The signed specialization uses a bijection of equation indices and one
coordinate bijection over each source axis. The axis graph itself is
directed, so an equivalence of the entire signature would exclude maps
identifying axes. Each pair of inverse graphs is checked by `Rows.bijection`
before its dependent entries are assembled. A bijectivity test on a single
forward graph would lose the primitive inverse slots.

`SignedLaw.toLaw` lets the same graphs drive term evaluation, detector
comparison and the existence test for functional invariant witnesses.
Reflection of predicate invariants and axis selection is a separate test
on those entries. Adding reflection to every `LawMap.Preserves` would
restrict the general directed comparisons of Example 22.2b.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- The signed comparison of the law and quantity layer of Example 22.2b.
Functional invariant identifications remain existential in `LawMap.Preserves`. -/
@[ext]
structure SignedLaw (L M : LawTypes.{u}) where
  /-- All equation names correspond in both directions. -/
  index : L.Index ≃ M.Index
  /-- Inputs at corresponding equations. -/
  input : ∀ i, L.Input i → M.Input (index i)
  /-- Term names at the same equation pair. -/
  term : ∀ i, L.Term i → M.Term (index i)
  /-- Values used in the term evaluation graph. -/
  result : ∀ i, L.Result i → M.Result (index i)
  /-- Detector names at the corresponding equations. -/
  detector : ∀ i, L.Detector i → M.Detector (index i)
  /-- Indices of functional invariants. -/
  quantity : L.Quantity → M.Quantity
  /-- Indices of predicate invariants. -/
  predicate : L.Predicate → M.Predicate
  /-- The directed comparison of signature axes. -/
  axis : L.Axis → M.Axis
  /-- Coordinate types correspond in both directions over each axis pair. -/
  coordinate : ∀ i, L.Coordinate i ≃ M.Coordinate (axis i)

variable {L M N P : LawTypes.{u}} {A B D : Type u}

namespace SignedLaw

/-- Use the forward graphs in all directed law tests of Example 22.2b.
The projection lemmas reduce these tests to the original signed components. -/
@[simps]
def toLaw (f : SignedLaw L M) : LawMap L M :=
  ⟨f.index, f.input, f.term, f.result, f.detector, f.quantity, f.predicate, f.axis,
    fun i => f.coordinate i⟩

/-- Diagonals for all graphs, including both directions of each bijection. -/
def identity (L : LawTypes.{u}) : SignedLaw L L :=
  ⟨Equiv.refl _, fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id, id,
    fun _ => Equiv.refl _⟩

/-- Compose the coordinate bijections at the intermediate axis selected by the first map. -/
def comp (f : SignedLaw L M) (g : SignedLaw M N) : SignedLaw L N :=
  ⟨f.index.trans g.index, fun i => g.input _ ∘ f.input i, fun i => g.term _ ∘ f.term i,
    fun i => g.result _ ∘ f.result i, fun i => g.detector _ ∘ f.detector i,
    g.quantity ∘ f.quantity, g.predicate ∘ f.predicate, g.axis ∘ f.axis,
    fun i => (f.coordinate i).trans (g.coordinate _)⟩

/-- The signed identity has the directed identity as its forward comparison. -/
theorem toLaw_identity (L : LawTypes.{u}) : (identity L).toLaw = LawMap.identity L := rfl

/-- The directed tests for a composite use the composite of the two forward comparisons. -/
theorem toLaw_comp (f : SignedLaw L M) (g : SignedLaw M N) :
    (f.comp g).toLaw = f.toLaw.comp g.toLaw := rfl

/-- The source diagonal is a left unit for signed comparisons. -/
theorem identity_comp (f : SignedLaw L M) : (identity L).comp f = f := rfl

/-- The target diagonal is a right unit for signed comparisons. -/
theorem comp_identity (f : SignedLaw L M) : f.comp (identity M) = f := rfl

/-- Associativity includes the inverse coordinate maps in their dependent fibers. -/
theorem comp_assoc (f : SignedLaw L M) (g : SignedLaw M N) (h : SignedLaw N P) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- The two equation graphs determine the target carriers for all four directed families. -/
def lawRows (L M : LawTypes.{u}) :
    Rows (Σ f : L.Index ≃ M.Index,
      (∀ i, L.Input i → M.Input (f i)) × (∀ i, L.Term i → M.Term (f i)) ×
      (∀ i, L.Result i → M.Result (f i)) × (∀ i, L.Detector i → M.Detector (f i))) :=
  (Rows.bijection L.Index M.Index).next fun f =>
    (Rows.graphs L.Input (M.Input ∘ f)).pair
      ((Rows.graphs L.Term (M.Term ∘ f)).pair
        ((Rows.graphs L.Result (M.Result ∘ f)).pair (Rows.graphs L.Detector (M.Detector ∘ f))))

/-- Each coordinate pair has its own two graphs, even when two axes have the same image. -/
def signatureRows (L M : LawTypes.{u}) :
    Rows (Σ f : L.Axis → M.Axis, ∀ i, L.Coordinate i ≃ M.Coordinate (f i)) :=
  (Rows.graph L.Axis M.Axis).next fun f =>
    Rows.family fun i => Rows.bijection (L.Coordinate i) (M.Coordinate (f i))

/-- Recover the signed data of Example 22.2b from the independent equation,
invariant and signature graphs, retaining all the inverse entries. -/
def rows (L M : LawTypes.{u}) : Rows (SignedLaw L M) :=
  ((lawRows L M).pair ((Rows.graph L.Quantity M.Quantity).pair
    ((Rows.graph L.Predicate M.Predicate).pair (signatureRows L M)))).pack
    { toFun := fun t => ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2,
        t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
      invFun := fun f =>
        (⟨f.index, f.input, f.term, f.result, f.detector⟩, f.quantity, f.predicate,
          ⟨f.axis, f.coordinate⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Both equation-index slots query the bijection reconstructed from the signed rows. -/
theorem index_slots (t : (rows L M).Data) (i : L.Index) (j : M.Index) :
    (t.1.1.val.1.graph () i j ↔ ((rows L M).assemble t).index i = j) ∧
    (t.1.1.val.2.graph () j i ↔ ((rows L M).assemble t).index.symm j = i) :=
  ⟨Rows.bijection_forward t.1.1 i j, Rows.bijection_backward t.1.1 i j⟩

/-- Both coordinate slots recover the maps over the actual image of the source axis. -/
theorem coordinate_slots (t : (rows L M).Data) (i : L.Axis) (x : L.Coordinate i)
    (y : M.Coordinate (((rows L M).assemble t).axis i)) :
    ((t.2.2.2.2 i).val.1.graph () x y ↔ ((rows L M).assemble t).coordinate i x = y) ∧
    ((t.2.2.2.2 i).val.2.graph () y x ↔ (((rows L M).assemble t).coordinate i).symm y = x) :=
  ⟨Rows.bijection_forward (t.2.2.2.2 i) x y, Rows.bijection_backward (t.2.2.2.2 i) x y⟩

end SignedLaw

namespace LawMap

/-- The two reverse implications for signed readings in Example 22.2b.
They test the same directed object, predicate and axis graphs as `Preserves`. -/
structure Reflects (f : LawMap L M) (a : A → B) (q : Quantities A L) (q' : Quantities B M) :
    Prop where
  /-- Predicate truth reflects at each object image. -/
  predicate : ∀ i x, q'.predicate (f.predicate i) (a x) → q.predicate i x
  /-- Axis selection reflects along the axis comparison. -/
  selected : ∀ i, q'.selected (f.axis i) → q.selected i

variable {f : LawMap L M} {g : LawMap M N} {a : A → B} {b : B → D}
  {e : Equations L} {e' : Equations M}
  {q : Quantities A L} {q' : Quantities B M} {q'' : Quantities D N}

/-- The diagonal reflects both readings for any quantity data. -/
theorem reflects_id (q : Quantities A L) : (identity L).Reflects id q q :=
  ⟨fun _ _ => id, fun _ => id⟩

/-- Reflection composes in reverse order along the same intermediate points. -/
theorem Reflects.comp (h : f.Reflects a q q') (k : g.Reflects b q' q'') :
    (f.comp g).Reflects (b ∘ a) q q'' where
  predicate i x p := h.predicate i x (k.predicate _ _ p)
  selected i p := h.selected i (k.selected _ p)

/-- Recover the predicate invariant equivalence on every object of Example 22.2b. -/
theorem Preserves.predicate_iff (h : f.Preserves a e q e' q') (k : f.Reflects a q q')
    (i : L.Predicate) (x : A) :
    q.predicate i x ↔ q'.predicate (f.predicate i) (a x) :=
  ⟨h.predicate i x, k.predicate i x⟩

/-- Recover the axis selection equivalence without assuming the axis map invertible. -/
theorem Preserves.selected_iff (h : f.Preserves a e q e' q') (k : f.Reflects a q q')
    (i : L.Axis) : q.selected i ↔ q'.selected (f.axis i) :=
  ⟨h.selected i, k.selected i⟩

end LawMap

namespace SignedLaw

variable {e : Equations L} {e' : Equations M} {q : Quantities A L} {q' : Quantities B M}

/-- Among forward comparisons of Example 22.2b, reflection is exactly the two
pointwise equivalences on the primitive object, predicate and axis graphs. -/
theorem reflects_iff_graph (t : (rows L M).Data) (a : FunctionGraph A B)
    (h : ((rows L M).assemble t).toLaw.Preserves (FunctionGraph.value a) e q e' q') :
    ((rows L M).assemble t).toLaw.Reflects (FunctionGraph.value a) q q' ↔
      (∀ i j x y, t.2.2.1.graph () i j → a.graph () x y →
        (q.predicate i x ↔ q'.predicate j y)) ∧
      ∀ i j, t.2.2.2.1.graph () i j → (q.selected i ↔ q'.selected j) := by
  let f := ((rows L M).assemble t).toLaw
  have pred : ∀ i j, t.2.2.1.graph () i j ↔ f.predicate i = j :=
    FunctionGraph.mem_iff t.2.2.1
  have axis : ∀ i j, t.2.2.2.1.graph () i j ↔ f.axis i = j :=
    FunctionGraph.mem_iff t.2.2.2.1
  constructor
  · intro k
    constructor
    · intro i j x y hij hxy
      rw [← (pred _ _).mp hij, ← (FunctionGraph.mem_iff a _ _).mp hxy]
      exact h.predicate_iff k i x
    · intro i j hij
      rw [← (axis _ _).mp hij]
      exact h.selected_iff k i
  · rintro ⟨hp, hs⟩
    exact ⟨fun i x => (hp i _ x _ ((pred i _).mpr rfl)
      ((FunctionGraph.mem_iff a x _).mpr rfl)).mpr, fun i => (hs i _ ((axis i _).mpr rfl)).mpr⟩

end SignedLaw

end SHIGURE.Reconstruction.Geometry
