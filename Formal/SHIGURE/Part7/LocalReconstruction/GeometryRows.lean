import Formal.SHIGURE.Part7.LocalReconstruction.MixedTables
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleGraphs

/-! # Primitive rows for dependent geometry records (Example 22.2b)

## Implementation notes

`Rows` pairs a type of local answers with its reconstruction theorem.
Its fields specify the format and interpretation of each answer. In
particular a graph answer consists of the finite graph tables of Theorem
22.2. The dependent sum operation builds the next query type from the
unique outputs already available. Local tests are predicates on these
primitive outputs, before any structure-preserving map has been built.

The separate blocks can always be queried on one mixed finite support by
`Tables.mixedEquiv` and `MapTable.mixedEquiv`. The operation `graphs` below
uses the mixed form directly, including all the negative membership bits.
-/

noncomputable section

universe u v w x y

namespace SHIGURE.Reconstruction.Geometry

/-- A local format and the two inverse readings for that format. -/
structure Rows (A : Type u) where
  /-- Only this type occurs in a local record. -/
  Data : Type v
  /-- The inverse reconstructs every finite query, including negative answers. -/
  assemble : Data ≃ A

namespace Rows

variable {A : Type u} {B : Type w}

/-- Store a single primitive value, e.g. a chosen point or a type name. -/
def point (A : Type u) : Rows.{u,u} A where
  Data := Tables (fun _ : Unit => A)
  assemble :=
    { toFun := fun t => t.value ()
      invFun := fun a => Tables.read (fun _ => a)
      left_inv := fun _ => Tables.ext fun _ => rfl
      right_inv := fun _ => rfl }

/-- A possibly dependent family of scalar or membership answers. -/
def entries (V : A → Type w) : Rows.{max u w,max u w} (∀ i, V i) where
  Data := Tables V
  assemble := (Tables.equiv V).symm

/-- A total map need not have an inverse. -/
def graph (A : Type u) (B : Type w) : Rows.{max u w,max u w} (A → B) where
  Data := FunctionGraph A B
  assemble := (FunctionGraph.equiv A B).symm

/-- Store all typed graph slots, allowing any finite mix of indices. -/
def graphs (X : A → Type w) (Y : A → Type y) :
    Rows.{max u w y,max u w y} (∀ i, X i → Y i) where
  Data := MapTable X Y
  assemble := (MapTable.equiv X Y).symm

/-- Every graph composition is read by the existential middle value of (22.1). -/
theorem compose {C : Type y} (a : (graph A B).Data) (b : (graph B C).Data) (x : A) :
    (graph A C).assemble (MapTable.comp a b) x =
      (graph B C).assemble b ((graph A B).assemble a x) :=
  FunctionGraph.value_comp a b x

/-- Index a block by a primitive carrier, without fixing its cardinality. -/
def family {V : A → Type w} (q : ∀ i, Rows.{w,x} (V i)) :
    Rows.{max u w,max u x} (∀ i, V i) where
  Data := ∀ i, (q i).Data
  assemble := Equiv.piCongrRight (fun i => (q i).assemble)

/-- Independent blocks can be queried together. -/
def pair (p : Rows.{u,v} A) (q : Rows.{w,x} B) : Rows.{max u w,max v x} (A × B) where
  Data := p.Data × q.Data
  assemble := Equiv.prodCongr p.assemble q.assemble

/-- The next block may depend on the actual recovered lower values. -/
def next (p : Rows.{u,v} A) {V : A → Type w} (q : ∀ a, Rows.{w,x} (V a)) :
    Rows.{max u w,max v x} (Σ a, V a) where
  Data := Σ t : p.Data, (q (p.assemble t)).Data
  assemble := Equiv.sigmaCongr p.assemble (fun t => (q (p.assemble t)).assemble)

/-- Change field names or package independently recovered primitive entries. -/
def pack (p : Rows.{u,v} A) (e : A ≃ B) : Rows.{w,v} B where
  Data := p.Data
  assemble := p.assemble.trans e

/-- Impose equations or membership conditions on the primitive answers. -/
def check (p : Rows.{u,v} A) (P : A → Prop) : Rows.{u,v} {a : A // P a} where
  Data := {t : p.Data // P (p.assemble t)}
  assemble := p.assemble.subtypeEquiv (fun _ => Iff.rfl)

/-- Reading back a checked family really returns all the original answers. -/
theorem check_roundTrip (p : Rows.{u,v} A) (P : A → Prop) (t : (p.check P).Data) :
    (p.check P).assemble.symm ((p.check P).assemble t) = t :=
  (p.check P).assemble.symm_apply_apply _

/-- A pair of independently supplied functions satisfies both inverse tests. -/
def InversePair (f : (A → B) × (B → A)) : Prop :=
  (∀ a, f.2 (f.1 a) = a) ∧ ∀ b, f.1 (f.2 b) = b

/-- The explicit comparison keeps two total graphs and checks both composites. -/
def bijection (A : Type u) (B : Type w) : Rows.{max u w,max u w} (A ≃ B) :=
  (((graph A B).pair (graph B A)).check InversePair).pack
    { toFun := fun f => ⟨f.val.1, f.val.2, f.property.1, f.property.2⟩
      invFun := fun e => ⟨(e, e.symm), e.left_inv, e.right_inv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Each forward slot reads the image under the recovered bijection. -/
theorem bijection_forward (t : (bijection A B).Data) (a : A) (b : B) :
    MapTable.graph t.val.1 () a b ↔ (bijection A B).assemble t a = b :=
  FunctionGraph.mem_iff t.val.1 a b

/-- Inverse slots remain queryable after the two inverse tests. -/
theorem bijection_backward (t : (bijection A B).Data) (a : A) (b : B) :
    MapTable.graph t.val.2 () b a ↔ ((bijection A B).assemble t).symm b = a :=
  FunctionGraph.mem_iff t.val.2 b a

end Rows

end SHIGURE.Reconstruction.Geometry
