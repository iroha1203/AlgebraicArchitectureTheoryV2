import Formal.SHIGURE.Part7.LocalReconstruction.LocalObjects
import Mathlib.CategoryTheory.EqToHom

/-! # The category of primitive tables (Construction 22.1)

## Implementation notes

Arrow conditions use only the graph slots of the two local objects and
the total single-valued comparison graph. The preservation of a graph
covers ordinary, partial and marked operations in a single equation.
Domain preservation is retained explicitly for the comparison with (2.1).
Composition uses the existential formula (22.1) before taking any inverse.
-/

universe u

namespace SHIGURE.Reconstruction.LocalModel

open CategoryTheory

variable {T : Theory.{u}} {a b c : LocalModel T}

/-- Construction 22.1. Independent graph tables with forward preservation. -/
structure Hom (a b : LocalModel T) where
  /-- All pairs on all sorts, subject to functionality and totality. -/
  table : MapTable a.carrier b.carrier
  /-- The three kinds of operations commute on every defined input. -/
  operation : ∀ (o : Operation T.signature) x y, Primitive.graph a.tables o x y →
    Primitive.graph b.tables o (x.map table.apply) (table.apply _ y)
  /-- Relations only need to be preserved forwards. -/
  relation : ∀ r x, x ∈ Primitive.relation a.tables r →
    x.map table.apply ∈ Primitive.relation b.tables r
  /-- The domain of a partial operation maps into the target domain. -/
  domain : ∀ p x, x ∈ Primitive.domain a.tables p →
    x.map table.apply ∈ Primitive.domain b.tables p

namespace Hom

/-- The comparison graph recovers all its slots from the output maps. -/
@[ext] theorem ext {f g : Hom a b} (h : ∀ s x, f.table.apply s x = g.table.apply s x) :
    f = g := by
  have e : f.table = g.table := MapTable.ext h
  cases f
  cases g
  cases e
  rfl

/-- Preservation of the graph forces preservation of the constant value slot. -/
theorem constant (f : Hom a b) (i : T.signature.Total)
    (hi : (T.signature.totalArity i).inputs = []) (x) :
    f.table.apply _ (a.tables.value (.constant i hi x)) =
      b.tables.value (.constant i hi (x.map f.table.apply)) :=
  (b.valid.total i).1 (f.operation (.total i) x _ (a.valid.constant i hi x))
    (b.valid.constant i hi _)

/-- All outputs of the diagonal graph agree simultaneously with the identity family. -/
theorem diagonal_outputs (a : LocalModel T) :
    (MapTable.read (X := a.carrier) (Y := a.carrier) fun _ => id).apply = fun _ => id :=
  (MapTable.equiv a.carrier a.carrier).left_inv _

/-- The family of diagonal graphs on all sorts. -/
def diagonal (a : LocalModel T) : Hom a a where
  table := MapTable.read fun _ => id
  operation := by
    intro o x y hy
    rw [diagonal_outputs, Assignment.map_id]
    exact hy
  relation := by
    intro r x hx
    rw [diagonal_outputs, Assignment.map_id]
    exact hx
  domain := by
    intro p x hx
    rw [diagonal_outputs, Assignment.map_id]
    exact hx

/-- Recovering the output of (22.1) at every sort gives function composition. -/
theorem compose_outputs (f : Hom a b) (g : Hom b c) :
    (f.table.comp g.table).apply = fun s => g.table.apply s ∘ f.table.apply s :=
  funext fun s => funext (MapTable.apply_comp _ _ s)

/-- Relational composition of comparison graphs preserves all the same slots. -/
def comp (f : Hom a b) (g : Hom b c) : Hom a c where
  table := f.table.comp g.table
  operation := by
    intro o x y hy
    rw [compose_outputs]
    exact g.operation _ _ _ (f.operation o x y hy)
  relation := by
    intro r x hx
    rw [compose_outputs]
    exact g.relation r _ (f.relation r x hx)
  domain := by
    intro p x hx
    rw [compose_outputs]
    exact g.domain p _ (f.domain p x hx)

end Hom

/-- Construction 22.1 makes the compatible families into a category on arbitrary carriers. -/
instance category : Category.{u} (LocalModel T) where
  Hom := Hom
  id := Hom.diagonal
  comp := Hom.comp
  id_comp f := Hom.ext fun s x => by
    simp only [Hom.comp, Hom.diagonal, MapTable.apply_comp, MapTable.apply_read, id]
  comp_id f := Hom.ext fun s x => by
    simp only [Hom.comp, Hom.diagonal, MapTable.apply_comp, MapTable.apply_read, id]
  assoc f g h := Hom.ext fun s x => by simp only [Hom.comp, MapTable.apply_comp]

/-- Comparison at a sort is enough to check equality of all finite graph tables. -/
theorem hom_ext {f g : a ⟶ b} (h : ∀ s x, f.table.apply s x = g.table.apply s x) :
    f = g := Hom.ext h

/-- The identity acts by the diagonal graph. -/
@[simp] theorem id_apply (a : LocalModel T) (s x) :
    (𝟙 a : a ⟶ a).table.apply s x = x := MapTable.apply_read _ _ _

/-- The composition normal form, with existential middle point eliminated by uniqueness. -/
@[simp] theorem comp_apply (f : a ⟶ b) (g : b ⟶ c) (s x) :
    (f ≫ g).table.apply s x = g.table.apply s (f.table.apply s x) :=
  MapTable.apply_comp _ _ _ _

/-- Equation (22.1) on the actual Hom of the local category. -/
theorem comp_graph (f : a ⟶ b) (g : b ⟶ c) (s x z) :
    (f ≫ g).table.graph s x z ↔ ∃ y, f.table.graph s x y ∧ g.table.graph s y z :=
  Iff.rfl

/-- Equality of local objects transports an element in its named carrier. -/
theorem eqToHom_apply (h : a = b) (s x) :
    (eqToHom h).table.apply s x = cast (congrArg (fun A => A.carrier s) h) x := by
  subst b
  exact id_apply _ _ _

/-- Theorem 22.2. The graph conditions imply all five clauses on native arrows in (2.1). -/
noncomputable def assembleHom (f : a ⟶ b) : a.assemble ⟶ b.assemble :=
  ObjectProperty.homMk {
    onSort := f.table.apply
    total_comm := by
      intro i x
      have h := f.operation (.total i) x _ ((Primitive.graph_assemble _ a.valid _ _ _).mpr
        ((a.assemble.obj.graph_total_iff i x _).mpr rfl))
      exact ((b.assemble.obj.graph_total_iff _ _ _).mp
        ((Primitive.graph_assemble _ b.valid _ _ _).mp h)).symm
    relation_mem := f.relation
    partial_mem := f.domain
    partial_comm := by
      intro p x
      have h := f.operation (.partialOp p) x.val _ ((Primitive.graph_assemble _ a.valid _ _ _).mpr
        ((a.assemble.obj.graph_partial_iff p x.val _).mpr ⟨x.property, rfl⟩))
      obtain ⟨_, e⟩ := (b.assemble.obj.graph_partial_iff _ _ _).mp
        ((Primitive.graph_assemble _ b.valid _ _ _).mp h)
      exact e.symm
    quantity_comm := fun q x => (f.operation (.quantity q) x _ rfl).symm
  }

/-- The recovered arrow acts by the graph output on each sort. -/
@[simp] theorem assembleHom_apply (f : a ⟶ b) (s x) :
    (assembleHom f).hom.onSort s x = f.table.apply s x := rfl

/-- The assembly functor on the whole local category, including noninvertible maps. -/
noncomputable def assembly (T : Theory.{u}) : LocalModel T ⥤ Model T where
  obj := assemble
  map := assembleHom
  map_id a := Model.hom_ext (id_apply a)
  map_comp f g := Model.hom_ext (comp_apply f g)

end SHIGURE.Reconstruction.LocalModel
