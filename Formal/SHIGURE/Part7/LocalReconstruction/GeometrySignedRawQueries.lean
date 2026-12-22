import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedQueries

/-! # Raw chart queries for signed comparisons in Example 22.2b

## Implementation notes

The target name selects a chart through the given return functor. A query
at that chart tests the inverse renaming, so transposing its arguments reads
the forward graph as well. Pairing a local datum with its variable permits
arbitrary candidate names. In the fiber of the recovered variable we can
then compare the answer directly with both original finite graph tables.
-/

universe u v

namespace SHIGURE.Reconstruction.Geometry.SignedQuery

open CategoryTheory

variable {L : Type u} {m : Mode} {glue diagrams : Bool}

/-- The raw links in Example 22.2b use the reconstructed coefficient rings. -/
local instance endpointRing (A : SignedRecord.{u,v} m glue diagrams L) :
    CommRing A.record.basic.names.Coeff := A.record.basic.data.ring

section Links

variable {X Y : SignedRecord.{u,v} m glue diagrams L} (f : X ⟶ Y)
  (i : Y.record.basic.names.Ctx)

/-- A reverse variable query reads the inverse link at any target name,
including names outside the image of the forward functor. -/
theorem variableName_inverse_iff (x : (X.record.basic.names.chart (f.val.back.obj i)).Coord)
    (y : (Y.record.basic.names.chart i).Coord) :
    answer f (.reverse (.variableName i y) (.variableName (f.val.back.obj i) x)) ↔
      (f.val.raw.atChart i).variableMap.symm y = x := by
  rw [reverse_iff]
  exact ⟨fun h => eq_of_heq (Reverse.variableName.inj h).2,
    congrArg (Reverse.variableName (f.val.back.obj i))⟩

/-- The same query detects the raw variable substitution in either mode. -/
theorem variableName_iff (x : (X.record.basic.names.chart (f.val.back.obj i)).Coord)
    (y : (Y.record.basic.names.chart i).Coord) :
    answer f (.reverse (.variableName i y) (.variableName (f.val.back.obj i) x)) ↔
      (f.val.raw.atChart i).variableMap x = y := by
  rw [variableName_inverse_iff, Equiv.symm_apply_eq, eq_comm]

/-- The inverse query on a local datum returns its variable as well as its value. -/
theorem datum_inverse_iff (x : Σ k, (X.record.basic.names.chart (f.val.back.obj i)).LocalData k)
    (y : Σ k, (Y.record.basic.names.chart i).LocalData k) :
    answer f (.reverse (.datum i y) (.datum (f.val.back.obj i) x)) ↔
      (f.val.raw.atChart i).total.symm y = x := by
  rw [reverse_iff]
  exact ⟨fun h => eq_of_heq (Reverse.datum.inj h).2,
    congrArg (Reverse.datum (f.val.back.obj i))⟩

/-- The forward test on the total space also covers candidates in a different fiber. -/
theorem datum_iff (x : Σ k, (X.record.basic.names.chart (f.val.back.obj i)).LocalData k)
    (y : Σ k, (Y.record.basic.names.chart i).LocalData k) :
    answer f (.reverse (.datum i y) (.datum (f.val.back.obj i) x)) ↔
      (f.val.raw.atChart i).total x = y := by
  rw [datum_inverse_iff, Equiv.symm_apply_eq, eq_comm]

/-- At the actual variable image the total query tests the individual data bijection. -/
theorem datum_fiber_iff (x : (X.record.basic.names.chart (f.val.back.obj i)).Coord)
    (a : (X.record.basic.names.chart (f.val.back.obj i)).LocalData x)
    (b : (Y.record.basic.names.chart i).LocalData ((f.val.raw.atChart i).variableMap x)) :
    answer f (.reverse (.datum i ⟨(f.val.raw.atChart i).variableMap x, b⟩)
      (.datum (f.val.back.obj i) ⟨x, a⟩)) ↔ (f.val.raw.atChart i).data x a = b := by
  rw [datum_iff, Renaming.total_apply]
  exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, congrArg (Sigma.mk _)⟩

/-- The inverse in each original data fiber is read without choosing a transport. -/
theorem datum_fiber_inverse_iff (x : (X.record.basic.names.chart (f.val.back.obj i)).Coord)
    (a : (X.record.basic.names.chart (f.val.back.obj i)).LocalData x)
    (b : (Y.record.basic.names.chart i).LocalData ((f.val.raw.atChart i).variableMap x)) :
    answer f (.reverse (.datum i ⟨(f.val.raw.atChart i).variableMap x, b⟩)
      (.datum (f.val.back.obj i) ⟨x, a⟩)) ↔ ((f.val.raw.atChart i).data x).symm b = a := by
  rw [datum_fiber_iff, Equiv.symm_apply_eq, eq_comm]

/-- The inverse comparison of relation indices keeps even repeated generators distinct. -/
theorem relation_inverse_iff (x : (X.record.basic.names.chart (f.val.back.obj i)).Relation)
    (y : (Y.record.basic.names.chart i).Relation) :
    answer f (.reverse (.relation i y) (.relation (f.val.back.obj i) x)) ↔
      (f.val.raw.atChart i).relation.symm y = x := by
  rw [reverse_iff]
  exact ⟨fun h => eq_of_heq (Reverse.relation.inj h).2,
    congrArg (Reverse.relation (f.val.back.obj i))⟩

/-- The same answer identifies the generator used in the forward polynomial square. -/
theorem relation_iff (x : (X.record.basic.names.chart (f.val.back.obj i)).Relation)
    (y : (Y.record.basic.names.chart i).Relation) :
    answer f (.reverse (.relation i y) (.relation (f.val.back.obj i) x)) ↔
      (f.val.raw.atChart i).relation x = y := by
  rw [relation_inverse_iff, Equiv.symm_apply_eq, eq_comm]

end Links

/-- Combine name and fiber slots before introducing the endpoints of
a six-layer comparison. This keeps the two dependent transports small. -/
private theorem total_slots {A B : Names L} (r : (Renaming.rows A B).Data)
    (x : Σ k, A.LocalData k) (y : Σ k, B.LocalData k) :
    let p := ((Renaming.rows A B).assemble r).total x = y
    ((r.1.1.val.1.graph () x.1 y.1 ∧
      ∃ b, (r.1.2 x.1).val.1.graph () x.2 b ∧ HEq b y.2) ↔ p) ∧
    ((r.1.1.val.2.graph () y.1 x.1 ∧
      ∃ b, (r.1.2 x.1).val.2.graph () b x.2 ∧ HEq b y.2) ↔ p) := by
  rcases x with ⟨k, a⟩
  rcases y with ⟨l, b⟩
  let v := (Rows.bijection A.Coord B.Coord).assemble r.1.1
  have h (i : A.Coord) (c : A.LocalData i) (d : B.LocalData (v i)) :
      ((r.1.2 i).val.2.graph () d c ↔ (r.1.2 i).val.1.graph () c d) := by
    rw [Rows.bijection_backward, Rows.bijection_forward, Equiv.symm_apply_eq, eq_comm]
  have k' : r.1.1.val.2.graph () l k ↔ r.1.1.val.1.graph () k l := by
    rw [Rows.bijection_backward, Rows.bijection_forward, Equiv.symm_apply_eq, eq_comm]
  simp only [k', h, and_self, Rows.bijection_forward]
  rw [Renaming.total_apply, Sigma.mk.injEq]
  exact and_congr Iff.rfl
    ⟨fun ⟨_, e, h'⟩ => (heq_of_eq e).trans h', fun h' => ⟨_, rfl, h'⟩⟩

section Explicit

variable {X Y : SignedRecord.{u,v} .explicit glue diagrams L}
  (t : (SignedRecord.comparisons X Y).Data) (i : Y.record.basic.names.Ctx)

/-- Project to the finite renaming tables over the actual returned name.
The projection keeps large dependent endpoint expressions out of the
later graph statements. -/
noncomputable def linkRows :
    let f := (SignedRecord.comparisons X Y).assemble t
    (Renaming.rows (X.record.basic.names.chart (f.val.back.obj i))
      (Y.record.basic.names.chart i)).Data :=
  t.val.2.2.2.2 i

/-- The projected rows are taken directly from the local table. -/
theorem linkRows_eq : linkRows t i = t.val.2.2.2.2 i := rfl

/-- Both original variable graphs give the assembled answer in the explicit mode
of Example 22.2b, even when the variable has no local data. -/
theorem variableName_slots :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : (X.record.basic.names.chart (f.val.back.obj i)).Coord)
      (y : (Y.record.basic.names.chart i).Coord),
    let p := answer f (.reverse (.variableName i y) (.variableName (f.val.back.obj i) x))
    ((linkRows t i).1.1.val.1.graph () x y ↔ p) ∧
      ((linkRows t i).1.1.val.2.graph () y x ↔ p) := by
  intro f x y
  exact ⟨(Rows.bijection_forward (linkRows t i).1.1 x y).trans (variableName_iff f i x y).symm,
    (Rows.bijection_backward (linkRows t i).1.1 x y).trans
      (variableName_inverse_iff f i x y).symm⟩

/-- Every pair of local-data slots in the explicit table is recovered by
one query on the two tagged values in Example 22.2b. -/
theorem datum_slots :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : (X.record.basic.names.chart (f.val.back.obj i)).Coord)
      (a : (X.record.basic.names.chart (f.val.back.obj i)).LocalData x)
      (b : (Y.record.basic.names.chart i).LocalData ((f.val.raw.atChart i).variableMap x)),
    let p := answer f (.reverse (.datum i ⟨(f.val.raw.atChart i).variableMap x, b⟩)
      (.datum (f.val.back.obj i) ⟨x, a⟩))
    (((linkRows t i).1.2 x).val.1.graph () a b ↔ p) ∧
      (((linkRows t i).1.2 x).val.2.graph () b a ↔ p) := by
  intro f x a b
  exact ⟨(Rows.bijection_forward ((linkRows t i).1.2 x) a b).trans
      (datum_fiber_iff f i x a b).symm,
    (Rows.bijection_backward ((linkRows t i).1.2 x) a b).trans
      (datum_fiber_inverse_iff f i x a b).symm⟩

/-- For arbitrary tagged data in Example 22.2b one can test the variable and the
value using just the two forward slots or just the two inverse slots. The variable
test rejects a wrong name even when the fibers have the same underlying type. -/
theorem datum_total_slots :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : Σ k, (X.record.basic.names.chart (f.val.back.obj i)).LocalData k)
      (y : Σ k, (Y.record.basic.names.chart i).LocalData k),
    let r := linkRows t i
    let p := answer f (.reverse (.datum i y) (.datum (f.val.back.obj i) x))
    ((r.1.1.val.1.graph () x.1 y.1 ∧
      ∃ b, (r.1.2 x.1).val.1.graph () x.2 b ∧ HEq b y.2) ↔ p) ∧
    ((r.1.1.val.2.graph () y.1 x.1 ∧
      ∃ b, (r.1.2 x.1).val.2.graph () b x.2 ∧ HEq b y.2) ↔ p) := by
  intro f x y
  have h := total_slots (A := X.record.basic.names.chart (f.val.back.obj i))
    (B := Y.record.basic.names.chart i) (linkRows t i) x y
  exact ⟨h.1.trans (datum_iff f i x y).symm, h.2.trans (datum_iff f i x y).symm⟩

/-- Both graph directions for every named relation are retained by the assembled
query in the explicit mode of Example 22.2b. -/
theorem relation_slots :
    let f := (SignedRecord.comparisons X Y).assemble t
    ∀ (x : (X.record.basic.names.chart (f.val.back.obj i)).Relation)
      (y : (Y.record.basic.names.chart i).Relation),
    let p := answer f (.reverse (.relation i y) (.relation (f.val.back.obj i) x))
    ((linkRows t i).2.val.1.graph () x y ↔ p) ∧
      ((linkRows t i).2.val.2.graph () y x ↔ p) := by
  intro f x y
  exact ⟨(Rows.bijection_forward (linkRows t i).2 x y).trans (relation_iff f i x y).symm,
    (Rows.bijection_backward (linkRows t i).2 x y).trans (relation_inverse_iff f i x y).symm⟩

end Explicit

end SHIGURE.Reconstruction.Geometry.SignedQuery
