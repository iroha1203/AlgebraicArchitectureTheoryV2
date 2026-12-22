import Formal.SHIGURE.Part7.LocalReconstruction.GeometryCoverage

/-! # Independent queries for the diagrams of a cover (Example 22.2b)

## Implementation notes

A candidate cover has no commutativity or coverage conditions attached.
Its index and vertex names are read first, then the dependent hom-sets
for its six families of arrows are known. Indexing the choice predicate
by those tables recovers exactly the diagram membership
queries used in the complete record. All validity tests can therefore
be made on the separate primitive answers.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

namespace Cover

variable {C : Type u} {E : C → C → Type u}

/-- The point names of a candidate, before specifying any arrows. -/
structure Vertices (C : Type u) where
  /-- Name of the root. -/
  root : C
  /-- Arbitrary type of indices. -/
  Index : Type u
  /-- Names of the pieces. -/
  piece : Index → C
  /-- Pairwise overlap names. -/
  pair : Index → Index → C
  /-- Triple overlap names. -/
  triple : Index → Index → Index → C

/-- The indices determine the three different graph domains. -/
def vertices (C : Type u) : Rows (Vertices C) :=
  ((Rows.point C).pair ((Rows.point (Type u)).next
    (V := fun I => (I → C) × (I → I → C) × (I → I → I → C))
    (fun I =>
      let one := Rows.graph I C
      let two := Rows.family fun _ : I => one
      one.pair (two.pair (Rows.family fun _ : I => two))))).pack
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
      invFun := fun d => (d.root, ⟨d.Index, d.piece, d.pair, d.triple⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Six families of names in the actual hom-sets fixed by the vertices. -/
structure Faces (E : C → C → Type u) (v : Vertices C) where
  /-- Piece to root. -/
  inclusion : ∀ i, E (v.piece i) v.root
  /-- Pair to first piece. -/
  left : ∀ i j, E (v.pair i j) (v.piece i)
  /-- Pair to second piece. -/
  right : ∀ i j, E (v.pair i j) (v.piece j)
  /-- Triple to first pair. -/
  first : ∀ i j k, E (v.triple i j k) (v.pair i j)
  /-- Triple to outer pair. -/
  outer : ∀ i j k, E (v.triple i j k) (v.pair i k)
  /-- Triple to last pair. -/
  last : ∀ i j k, E (v.triple i j k) (v.pair j k)

/-- The actual arrows may differ even when they have identical endpoints. -/
def faces (E : C → C → Type u) (v : Vertices C) : Rows (Faces E v) :=
  let inclusion := Rows.entries (fun i => E (v.piece i) v.root)
  let left := Rows.family fun i => Rows.entries (fun j => E (v.pair i j) (v.piece i))
  let right := Rows.family fun i => Rows.entries (fun j => E (v.pair i j) (v.piece j))
  let first := Rows.family fun i => Rows.family fun j =>
    Rows.entries (fun k => E (v.triple i j k) (v.pair i j))
  let outer := Rows.family fun i => Rows.family fun j =>
    Rows.entries (fun k => E (v.triple i j k) (v.pair i k))
  let last := Rows.family fun i => Rows.family fun j =>
    Rows.entries (fun k => E (v.triple i j k) (v.pair j k))
  ((inclusion.pair (left.pair right)).pair (first.pair (outer.pair last))).pack
    { toFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun d => ((d.inclusion, d.left, d.right), d.first, d.outer, d.last)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Each untested diagram has exactly one description by independent tables. -/
def rows (E : C → C → Type u) : Rows (Cover E) :=
  ((vertices C).next (V := Faces E) (faces E)).pack
    { toFun := fun p => ⟨p.1.root, p.1.Index, p.1.piece, p.1.pair, p.1.triple,
        p.2.inclusion, p.2.left, p.2.right, p.2.first, p.2.outer, p.2.last⟩
      invFun := fun d =>
        ⟨⟨d.root, d.Index, d.piece, d.pair, d.triple⟩,
          ⟨d.inclusion, d.left, d.right, d.first, d.outer, d.last⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end Cover

namespace Coverage

variable {N C : Type u} {E : C → C → Type u}

/-- A query for selection takes only independent tables of names and arrows. -/
def separated (N : Type u) (E : C → C → Type u) : Rows (Coverage N E) :=
  let bit := Rows.entries fun _ : C × N => Prop
  let chosen := (Rows.entries fun _ : (Cover.rows E).Data => Prop).pack
    (Equiv.arrowCongr (Cover.rows E).assemble (Equiv.refl Prop))
  (bit.pair (bit.pair chosen)).pack
    { toFun := fun p => ⟨(fun c n => p.1 (c, n)), (fun c n => p.2.1 (c, n)), p.2.2⟩
      invFun := fun d =>
        ((fun q => d.required q.1 q.2), (fun q => d.visible q.1 q.2), d.chosen)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The original diagram membership bit is recovered on every candidate. -/
theorem selected (t : (separated N E).Data) (z : (Cover.rows E).Data) :
    ((separated N E).assemble t).chosen ((Cover.rows E).assemble z) ↔ t.2.2.value z := by
  change t.2.2.value ((Cover.rows E).assemble.symm ((Cover.rows E).assemble z)) ↔ _
  rw [Equiv.symm_apply_apply]

/-- The exact validity condition on the independent point answers. -/
theorem valid_iff (t : (separated N E).Data) (s : Composition E)
    (allowPair : N → Prop) (context : C → N) :
    ((separated N E).assemble t).Valid s allowPair context ↔
      ∀ z : (Cover.rows E).Data, t.2.2.value z →
        let d := (Cover.rows E).assemble z
        d.Valid s ∧
          (∀ n, t.1.value (d.root, n) → (∃ i, t.2.1.value (d.piece i, n)) ∨
            (allowPair n ∧ ∃ i j, t.2.1.value (d.pair i j, n))) ∧
          ∀ i j, t.2.1.value (d.pair i j, context d.root) := by
  constructor
  · intro h z hz
    exact h _ ((selected t z).mpr hz)
  · intro h d hd
    obtain ⟨z, rfl⟩ := (Cover.rows E).assemble.surjective d
    exact h z ((selected t z).mp hd)

/-- These checked tables and those used in the complete record are interchangeable. -/
def separatedEquiv (N : Type u) (s : Composition E) (allowPair : N → Prop)
    (context : C → N) :
    ((separated N E).check (fun d => d.Valid s allowPair context)).Data ≃
      (rows N s allowPair context).Data :=
  (Rows.assemble _).trans (rows N s allowPair context).assemble.symm

end Coverage

end SHIGURE.Reconstruction.Geometry
