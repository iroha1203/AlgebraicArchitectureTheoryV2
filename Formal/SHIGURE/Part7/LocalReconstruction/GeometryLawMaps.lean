import Formal.SHIGURE.Part7.LocalReconstruction.GeometryLaws

/-! # Comparing laws, detectors and signature coordinates (Example 22.2b)

## Implementation notes

The value types vary with the indices. The comparisons for evaluation
and signature coordinates are part of a morphism. For invariant values
we retain only the correspondence of indices, and test for the existence
of an identification commuting with all the object values. Thus even
when two witnesses differ on unobserved values they do not produce
different morphisms.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- The primitive third-layer comparison, with types determined by the index maps. -/
structure LawMap (L M : LawTypes.{u}) where
  /-- Correspondence of law indices. -/
  index : L.Index → M.Index
  /-- Correspondence of inputs. -/
  input : ∀ i, L.Input i → M.Input (index i)
  /-- Correspondence of terms. -/
  term : ∀ i, L.Term i → M.Term (index i)
  /-- Comparison of evaluated results. -/
  result : ∀ i, L.Result i → M.Result (index i)
  /-- Comparison of detector names. -/
  detector : ∀ i, L.Detector i → M.Detector (index i)
  /-- Functional invariant indices. -/
  quantity : L.Quantity → M.Quantity
  /-- Predicate invariant indices. -/
  predicate : L.Predicate → M.Predicate
  /-- Signature axes. -/
  axis : L.Axis → M.Axis
  /-- Signature coordinate maps. -/
  coordinate : ∀ i, L.Coordinate i → M.Coordinate (axis i)

namespace LawMap

variable {L M N : LawTypes.{u}}

/-- The graph on indices determines the four dependent sets of input and output types. -/
def lawRows (L M : LawTypes.{u}) :
    Rows (Σ f : L.Index → M.Index,
      (∀ i, L.Input i → M.Input (f i)) × (∀ i, L.Term i → M.Term (f i)) ×
      (∀ i, L.Result i → M.Result (f i)) × (∀ i, L.Detector i → M.Detector (f i))) :=
  (Rows.graph L.Index M.Index).next fun f =>
    (Rows.graphs L.Input (M.Input ∘ f)).pair
      ((Rows.graphs L.Term (M.Term ∘ f)).pair
        ((Rows.graphs L.Result (M.Result ∘ f)).pair (Rows.graphs L.Detector (M.Detector ∘ f))))

/-- The coordinate graph is attached after the axis graph has been read. -/
def signatureRows (L M : LawTypes.{u}) :
    Rows (Σ f : L.Axis → M.Axis, ∀ i, L.Coordinate i → M.Coordinate (f i)) :=
  (Rows.graph L.Axis M.Axis).next fun f => Rows.graphs L.Coordinate (M.Coordinate ∘ f)

/-- All of the primitive graphs. No functional invariant identification is stored. -/
def rows (L M : LawTypes.{u}) : Rows (LawMap L M) :=
  ((lawRows L M).pair ((Rows.graph L.Quantity M.Quantity).pair
    ((Rows.graph L.Predicate M.Predicate).pair (signatureRows L M)))).pack
    { toFun := fun t => ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2,
        t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
      invFun := fun f =>
        (⟨f.index, f.input, f.term, f.result, f.detector⟩, f.quantity, f.predicate,
          ⟨f.axis, f.coordinate⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Identities at the actual dependent carriers. -/
def identity (L : LawTypes.{u}) : LawMap L L :=
  ⟨id, fun _ => id, fun _ => id, fun _ => id, fun _ => id, id, id, id, fun _ => id⟩

/-- Componentwise composition at the corresponding indices. -/
def comp (f : LawMap L M) (g : LawMap M N) : LawMap L N :=
  ⟨g.index ∘ f.index, fun i => g.input _ ∘ f.input i, fun i => g.term _ ∘ f.term i,
    fun i => g.result _ ∘ f.result i, fun i => g.detector _ ∘ f.detector i,
    g.quantity ∘ f.quantity, g.predicate ∘ f.predicate, g.axis ∘ f.axis,
    fun i => g.coordinate _ ∘ f.coordinate i⟩

variable {A B D : Type u}

/-- Tests on all original terms, detectors, quantities and signature coordinates. -/
structure Preserves (f : LawMap L M) (a : A → B) (e : Equations L) (q : Quantities A L)
    (e' : Equations M) (q' : Quantities B M) : Prop where
  /-- Every declared law keeps its role. -/
  role : ∀ i, e.role i = e'.role (f.index i)
  /-- The left term. -/
  left : ∀ i, f.term i (e.sides i).1 = (e'.sides (f.index i)).1
  /-- The right term. -/
  right : ∀ i, f.term i (e.sides i).2 = (e'.sides (f.index i)).2
  /-- The image of a designated input is designated. -/
  specified : ∀ i x, e.specified i x → e'.specified (f.index i) (f.input i x)
  /-- Each defined source value has a corresponding target value.
  If a term is undefined at a source input, this clause imposes no constraint on that pair. -/
  eval : ∀ i t x y, e.eval i t x y →
    e'.eval (f.index i) (f.term i t) (f.input i x) (f.result i y)
  /-- The selected detectors correspond. -/
  detector : ∀ i, f.detector i (e.detector i) = e'.detector (f.index i)
  /-- Detection is preserved on all input rows. -/
  detects : ∀ i d x, e.detects i d x →
    e'.detects (f.index i) (f.detector i d) (f.input i x)
  /-- An identification exists, with a single choice sufficient for every object value. -/
  quantity : ∀ i, ∃ w : L.Value i ≃ M.Value (f.quantity i),
    ∀ x, w (q.value i x) = q'.value (f.quantity i) (a x)
  /-- Predicate invariants are preserved. -/
  predicate : ∀ i x, q.predicate i x → q'.predicate (f.predicate i) (a x)
  /-- Signature selection is preserved. -/
  selected : ∀ i, q.selected i → q'.selected (f.axis i)
  /-- The actual signature values commute with the object map. -/
  coordinate : ∀ i x, f.coordinate i (q.coordinate i x) = q'.coordinate (f.axis i) (a x)

/-- Identity preserves every reading. -/
theorem preserves_id (e : Equations L) (q : Quantities A L) :
    (identity L).Preserves id e q e q :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => id, fun _ _ _ _ => id, fun _ => rfl,
    fun _ _ _ => id, fun _ => ⟨Equiv.refl _, fun _ => rfl⟩, fun _ _ => id,
    fun _ => id, fun _ _ => rfl⟩

/-- The existential invariant test composes without choosing any global witness. -/
theorem Preserves.comp {f : LawMap L M} {g : LawMap M N} {a : A → B} {b : B → D}
    {e : Equations L} {q : Quantities A L} {e' : Equations M} {q' : Quantities B M}
    {e'' : Equations N} {q'' : Quantities D N}
    (h : f.Preserves a e q e' q') (k : g.Preserves b e' q' e'' q'') :
    (f.comp g).Preserves (b ∘ a) e q e'' q'' where
  role i := (h.role i).trans (k.role _)
  left i := (congrArg (g.term _) (h.left i)).trans (k.left _)
  right i := (congrArg (g.term _) (h.right i)).trans (k.right _)
  specified i x p := k.specified _ _ (h.specified i x p)
  eval i t x y p := k.eval _ _ _ _ (h.eval i t x y p)
  detector i := (congrArg (g.detector _) (h.detector i)).trans (k.detector _)
  detects i d x p := k.detects _ _ _ (h.detects i d x p)
  quantity i := by
    obtain ⟨w, hw⟩ := h.quantity i
    obtain ⟨v, hv⟩ := k.quantity (f.quantity i)
    exact ⟨w.trans v, fun x => (congrArg v (hw x)).trans (hv _)⟩
  predicate i x p := k.predicate _ _ (h.predicate i x p)
  selected i p := k.selected _ (h.selected i p)
  coordinate i x := (congrArg (g.coordinate _) (h.coordinate i x)).trans (k.coordinate _ _)

end LawMap

end SHIGURE.Reconstruction.Geometry
