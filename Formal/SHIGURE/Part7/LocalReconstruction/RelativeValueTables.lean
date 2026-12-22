import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeValueFields

/-! # Finite graph assembly for E, V and equation (20.2a) in Setting 22.4

## Implementation notes

Apply the dependent row construction first to the value carriers and
then to three independent blocks. The membership block is indexed by
the carrier, so no choice of a solution or even a record is necessary
to query it. The marked block includes all candidates whether permitted
or not. Only after assembling those outputs do we test the transport
and comparison equations.
-/

noncomputable section

universe b h v u w m k

namespace SHIGURE.Reconstruction.Relative.ValueFields

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges SolutionFamily Geometry

variable {U : Type b} [Category.{h} U] (R : Records.{b,h,v,u,w,m} U)

/-- Independent graphs over the given value carriers. -/
def rows (E : U → Type k) : Rows (ValueFields R E) :=
  let actions := Rows.family fun a => Rows.family fun b =>
    Rows.family fun _ : a ⟶ b => Rows.graph (E a) (E b)
  let members := Rows.family fun a => Rows.entries fun _ : E a => Prop
  let readings := Rows.family fun a =>
    Rows.graphs (fun c : R.changes.obj ⟨a⟩ =>
      Changes.Identification ((R.endpoint.app a).obj c) (R.input a)) (fun _ => E a)
  (actions.pair (members.pair readings)).pack
    { toFun := fun p => ⟨fun {a b} => p.1 a b, p.2.1, p.2.2⟩
      invFun := fun d => (@d.act, d.allow, d.value)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The pointwise value map is determined by the first block, even on
inputs disallowed in the second block. -/
theorem act_graph {E : U → Type k} (t : (rows R E).Data)
    {a b : U} (τ : a ⟶ b) (x : E a) (y : E b) :
    (t.1 a b τ).graph () x y ↔ ((rows R E).assemble t).act τ x = y :=
  FunctionGraph.mem_iff _ _ _

/-- Membership is a separate primitive bit. -/
theorem allow_graph {E : U → Type k} (t : (rows R E).Data) (a : U) (x : E a) :
    (t.2.1 a).value x ↔ ((rows R E).assemble t).allow a x := Iff.rfl

/-- The exact endpoint identification is an argument of the third block. -/
theorem reading_graph {E : U → Type k} (t : (rows R E).Data)
    (a : U) (c : R.changes.obj ⟨a⟩)
    (p : Changes.Identification ((R.endpoint.app a).obj c) (R.input a)) (x : E a) :
    (t.2.2 a).graph c p x ↔ ((rows R E).assemble t).value a c p = x :=
  MapTable.graph_iff _ _ _ _

/-- Read the carrier table before the typed graph blocks and impose all five tests. -/
def tables : Rows (Evaluation.{b,h,v,u,w,m,k} R) :=
  ((Rows.entries (fun _ : U => Type k)).next
    (V := fun E => {d : ValueFields R E // d.Valid})
    (fun E => (rows R E).check Valid)).pack (equivalence R)

/-- The newly assembled evaluation recovers every carrier name on the nose. -/
theorem carrier_entry (t : (tables.{b,h,v,u,w,m,k} R).Data) (a : U) :
    ((tables R).assemble t).values.obj a = t.1.value a := rfl

/-- For every transported value the corresponding graph is the first input graph. -/
theorem value_entry (t : (tables.{b,h,v,u,w,m,k} R).Data)
    {a b : U} (τ : a ⟶ b) (x : t.1.value a) (y : t.1.value b) :
    (Presentation.valueGraph ((tables R).assemble t) τ).graph () x y ↔
      (t.2.val.1 a b τ).graph () x y :=
  (act_graph R t.2.val τ x y).symm

/-- The transport of an allowed value is the restriction of that very graph.
Thus its action cannot be chosen independently after reading permission. -/
theorem allowed_entry (t : (tables.{b,h,v,u,w,m,k} R).Data)
    {a b : U} (τ : a ⟶ b)
    (x : ((tables R).assemble t).allowed.obj a)
    (y : ((tables R).assemble t).allowed.obj b) :
    (Presentation.allowedGraph ((tables R).assemble t) τ).graph () x y ↔
      (t.2.val.1 a b τ).graph () x.val y.val := by
  rw [← value_entry, MapTable.graph_iff, MapTable.graph_iff, ← Presentation.allowed_value]
  exact Subtype.ext_iff

/-- Permission is exactly the independent bit, also outside the image of evaluation. -/
theorem allow_entry (t : (tables.{b,h,v,u,w,m,k} R).Data) (a : U) (x : t.1.value a) :
    x ∈ ((tables R).assemble t).allowed.obj a ↔ (t.2.val.2.1 a).value x := Iff.rfl

/-- Reading at any proposed identification compares the original finite entry. -/
theorem evaluation_entry (t : (tables.{b,h,v,u,w,m,k} R).Data) (a : U)
    (c : R.changes.obj ⟨a⟩)
    (p : Changes.Identification ((R.endpoint.app a).obj c) (R.input a)) (x : t.1.value a) :
    ((tables R).assemble t).read a c ((Changes.identification _ _).symm p) = x ↔
      (t.2.val.2.2 a).graph c p x :=
  (reading_graph R t.2.val a c p x).symm

end SHIGURE.Reconstruction.Relative.ValueFields
