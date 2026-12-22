import Formal.SHIGURE.Part7.LocalReconstruction.GeometryStructure

/-! # Coverage and overlap queries (Example 22.2b)

## Implementation notes

A candidate cover specifies names of all its pieces, pairwise and triple
overlaps and the actual arrows between them. A membership table selects
such diagrams. Selection is tested on the primitive composition table.
In particular a cone with the right vertices and the wrong arrows fails.
The requirement type can distinguish support, equations, witnesses, axes
and context visibility. Only the equation and witness roles may be
discharged on a pair. Each pair must make its root context visible.
The extra universal condition for ordered contexts is imposed separately.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- A typed graph map, without any functor laws. -/
structure OnArrows {C D : Type u} (E : C → C → Type u) (F : D → D → Type u) where
  /-- The map on names. -/
  obj : C → D
  /-- An arrow map with the prescribed endpoints. -/
  map : ∀ {i j}, E i j → F (obj i) (obj j)

namespace OnArrows

variable {C D H : Type u} {E : C → C → Type u} {F : D → D → Type u}
  {G : H → H → Type u}

/-- The object graph determines which graph rows are available on each hom-set. -/
def rows (E : C → C → Type u) (F : D → D → Type u) : Rows (OnArrows E F) :=
  ((Rows.graph C D).next
    (V := fun f => ∀ i j, E i j → F (f i) (f j))
    (fun f => Rows.family fun i => Rows.family fun j => Rows.graph (E i j) (F (f i) (f j)))).pack
    { toFun := fun t => ⟨t.1, fun {i j} => t.2 i j⟩
      invFun := fun f => ⟨f.obj, @f.map⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The identity graph map. -/
def identity (E : C → C → Type u) : OnArrows E E := ⟨id, id⟩

/-- Ordinary function composition on both sorts. -/
def comp (f : OnArrows E F) (g : OnArrows F G) : OnArrows E G :=
  ⟨g.obj ∘ f.obj, fun a => g.map (f.map a)⟩

/-- The two tests for a functor on the supplied composition tables. -/
structure Preserves (f : OnArrows E F) (s : Composition E) (t : Composition F) : Prop where
  /-- It preserves each identity. -/
  unit : ∀ i, f.map (s.unit i) = t.unit (f.obj i)
  /-- It preserves all composable pairs. -/
  mul : ∀ {i j k} (a : E i j) (b : E j k),
    f.map (s.mul a b) = t.mul (f.map a) (f.map b)

/-- Functoriality of the identity comparison. -/
theorem preserves_id (s : Composition E) : (identity E).Preserves s s :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Functoriality of the componentwise composite. -/
theorem Preserves.comp {f : OnArrows E F} {g : OnArrows F G}
    {s : Composition E} {t : Composition F} {r : Composition G}
    (a : f.Preserves s t) (b : g.Preserves t r) : (f.comp g).Preserves s r :=
  ⟨fun i => (congrArg g.map (a.unit i)).trans (b.unit _),
   fun x y => (congrArg g.map (a.mul x y)).trans (b.mul _ _)⟩

/-- These conditions give a genuine functor on the reconstructed categories. -/
def functor (f : OnArrows E F) {s : Composition E} {t : Composition F}
    (p : f.Preserves s t) (hs : s.Valid) (ht : t.Valid) :
    letI := s.category hs
    letI := t.category ht
    CategoryTheory.Functor C D := by
  letI := s.category hs
  letI := t.category ht
  exact ⟨f.obj, f.map, p.unit, p.mul⟩

end OnArrows

/-- The raw indexing diagram of one candidate covering family. -/
structure Cover {C : Type u} (E : C → C → Type u) where
  /-- The covered object. -/
  root : C
  /-- The family of pieces, with arbitrary index type. -/
  Index : Type u
  /-- Named pieces. -/
  piece : Index → C
  /-- Pairwise overlap. -/
  pair : Index → Index → C
  /-- Triple overlap. -/
  triple : Index → Index → Index → C
  /-- Inclusions of pieces. -/
  inclusion : ∀ i, E (piece i) root
  /-- First projection from an overlap. -/
  left : ∀ i j, E (pair i j) (piece i)
  /-- Second projection from an overlap. -/
  right : ∀ i j, E (pair i j) (piece j)
  /-- The first pair in a triple. -/
  first : ∀ i j k, E (triple i j k) (pair i j)
  /-- The outer pair in a triple. -/
  outer : ∀ i j k, E (triple i j k) (pair i k)
  /-- The last pair in a triple. -/
  last : ∀ i j k, E (triple i j k) (pair j k)

namespace Cover

variable {C D : Type u} {E : C → C → Type u} {F : D → D → Type u}

/-- Forward image of a diagram, retaining all its overlap arrows. -/
def map (f : OnArrows E F) (d : Cover E) : Cover F where
  root := f.obj d.root
  Index := d.Index
  piece i := f.obj (d.piece i)
  pair i j := f.obj (d.pair i j)
  triple i j k := f.obj (d.triple i j k)
  inclusion i := f.map (d.inclusion i)
  left i j := f.map (d.left i j)
  right i j := f.map (d.right i j)
  first i j k := f.map (d.first i j k)
  outer i j k := f.map (d.outer i j k)
  last i j k := f.map (d.last i j k)

/-- Each square and all three faces of a triple commute in the specified contexts. -/
structure Valid (d : Cover E) (s : Composition E) : Prop where
  /-- Pairwise compatibility. -/
  pair : ∀ i j, s.mul (d.left i j) (d.inclusion i) =
    s.mul (d.right i j) (d.inclusion j)
  /-- Two routes to the first piece. -/
  first : ∀ i j k, s.mul (d.first i j k) (d.left i j) =
    s.mul (d.outer i j k) (d.left i k)
  /-- Two routes to the middle piece. -/
  middle : ∀ i j k, s.mul (d.first i j k) (d.right i j) =
    s.mul (d.last i j k) (d.left j k)
  /-- Two routes to the last piece. -/
  last : ∀ i j k, s.mul (d.outer i j k) (d.right i k) =
    s.mul (d.last i j k) (d.right j k)

/-- A real functor takes a commutative diagram to a commutative diagram. -/
theorem Valid.map {d : Cover E} {s : Composition E} {t : Composition F}
    (p : d.Valid s) {f : OnArrows E F} (h : f.Preserves s t) : (d.map f).Valid t := by
  constructor <;> intros <;> simp only [Cover.map, ← h.mul]
  · exact congrArg f.map (p.pair _ _)
  · exact congrArg f.map (p.first _ _ _)
  · exact congrArg f.map (p.middle _ _ _)
  · exact congrArg f.map (p.last _ _ _)

end Cover

/-- Coverage is tested by independent requirement, visibility and diagram membership bits. -/
structure Coverage (N : Type u) {C : Type u} (E : C → C → Type u) where
  /-- Required readings at a root. -/
  required : C → N → Prop
  /-- Visibility at a piece or an overlap. -/
  visible : C → N → Prop
  /-- Which diagrams are selected. -/
  chosen : Cover E → Prop

namespace Coverage

variable {N C : Type u} {E : C → C → Type u}

/-- The actual coverage condition, independent of any reconstructed sheaf. -/
def Valid (d : Coverage N E) (s : Composition E) (allowPair : N → Prop)
    (context : C → N) : Prop :=
  ∀ p, d.chosen p → p.Valid s ∧
    (∀ n, d.required p.root n → (∃ i, d.visible (p.piece i) n) ∨
      (allowPair n ∧ ∃ i j, d.visible (p.pair i j) n)) ∧
    ∀ i j, d.visible (p.pair i j) (context p.root)

/-- Arbitrary sets of candidate diagrams are tabulated before the conditions are checked. -/
def entries (N : Type u) (E : C → C → Type u) : Rows (Coverage N E) :=
  ((Rows.entries fun _ : C × N => Prop).pair
    ((Rows.entries fun _ : C × N => Prop).pair (Rows.entries fun _ : Cover E => Prop))).pack
    { toFun := fun p => ⟨(fun c n => p.1 (c, n)), (fun c n => p.2.1 (c, n)), p.2.2⟩
      invFun := fun d =>
        ((fun q => d.required q.1 q.2), (fun q => d.visible q.1 q.2), d.chosen)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Exact reconstruction on all names and all actual overlap arrows. -/
def rows (N : Type u) (s : Composition E) (allowPair : N → Prop) (context : C → N) :
    Rows {d : Coverage N E // d.Valid s allowPair context} :=
  (entries N E).check (fun d => d.Valid s allowPair context)

end Coverage

end SHIGURE.Reconstruction.Geometry
