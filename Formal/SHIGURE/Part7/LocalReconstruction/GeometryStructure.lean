import Formal.SHIGURE.Part7.LocalReconstruction.GeometryConfigurations

/-! # Object formation and operations on Atoms (Example 22.2b)

## Implementation notes

The endpoints of an operation are the two indices of its carrier. This
retains all parallel operations. Composition and its laws are used again
for the category of contexts. Relations and identifications on a finite
family are arbitrary membership tables subject to support on that family.
Composition fills in both relations on a finite family. Formation also
accepts all other configurations. All three components at the endpoints
are tested for each individual operation.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Geometry

/-- Identity and composition values for an arbitrary directed graph of types. -/
structure Composition {I : Type u} (E : I → I → Type u) where
  /-- Identity at each vertex. -/
  unit : ∀ i, E i i
  /-- Composition at the specified common endpoint. -/
  mul : ∀ {i j k}, E i j → E j k → E i k

namespace Composition

variable {I : Type u} {E : I → I → Type u}

/-- Category equations, all on primitive outputs. -/
structure Valid (d : Composition E) : Prop where
  /-- Composing first with an identity. -/
  left : ∀ {i j} (f : E i j), d.mul (d.unit i) f = f
  /-- Composing last with an identity. -/
  right : ∀ {i j} (f : E i j), d.mul f (d.unit j) = f
  /-- Every composable triple is tested. -/
  assoc : ∀ {i j k l} (f : E i j) (g : E j k) (h : E k l),
    d.mul (d.mul f g) h = d.mul f (d.mul g h)

/-- Identity entries and graphs on composable pairs, before imposing equations. -/
def rows (E : I → I → Type u) : Rows (Composition E) :=
  ((Rows.entries fun i => E i i).pair
    (Rows.graphs (fun q : I × I × I => E q.1 q.2.1 × E q.2.1 q.2.2)
      (fun q => E q.1 q.2.2))).pack
    { toFun := fun a => ⟨a.1, fun {i j k} f g => a.2 (i, j, k) (f, g)⟩
      invFun := fun d => (d.unit, fun _ p => d.mul p.1 p.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The checked tables actually supply a category on the named objects. -/
def category (d : Composition E) (h : d.Valid) : CategoryTheory.Category I where
  Hom := E
  id := d.unit
  comp := d.mul
  id_comp := h.left
  comp_id := h.right
  assoc := h.assoc

end Composition

/-- All structure entries, with endpoints indexed by the declared object carrier. -/
structure Operations (A : Type u) {I : Type u} (E : I → I → Type u) where
  /-- Composition relation of each finite Atom family. -/
  related : Finset A → A → A → Prop
  /-- Identifications of the same family. -/
  identified : Finset A → A → A → Prop
  /-- Object formation for all configurations, including compositions. -/
  formation : Formation A I
  /-- Identity and composition operations on the typed operation sets. -/
  compose : Composition E
  /-- Each operation acts on individual Atoms. -/
  act : ∀ {i j}, E i j → A → A

namespace Operations

variable {A I : Type u} {E : I → I → Type u}

/-- Compose one finite input family with its two independently specified relations. -/
def configuration (o : Operations A E) (F : Finset A) : Configuration A :=
  ⟨fun a => a ∈ F, o.related F, o.identified F⟩

/-- The three primitive projections of a finite composition. -/
theorem configuration_entries (o : Operations A E) (F : Finset A) :
    (o.configuration F).member = (fun a => a ∈ F) ∧
    (o.configuration F).related = o.related F ∧
    (o.configuration F).identified = o.identified F :=
  ⟨rfl, rfl, rfl⟩

/-- Form the object at the computed configuration. -/
def generated (o : Operations A E) (F : Finset A) : I :=
  o.formation.form (o.configuration F)

/-- The generated name is the formation value on the specified composition. -/
theorem generated_eq (o : Operations A E) (F : Finset A) :
    o.generated F = o.formation.form (o.configuration F) := rfl

/-- Primitive conditions on relations, object operations and their Atom actions. -/
structure Valid (o : Operations A E) : Prop where
  /-- No relation involves an Atom outside its family. -/
  support : ∀ F a b, o.related F a b ∨ o.identified F a b → a ∈ F ∧ b ∈ F
  /-- A formed object retains the entire input configuration. -/
  formation : ∀ c, o.formation.config (o.formation.form c) = c
  /-- The actual action of each selected operation preserves all three predicates. -/
  action : ∀ {i j} (f : E i j), (o.formation.config i).Preserves
    (o.formation.config j) (o.act f)
  /-- The chosen operations compose associatively and have identities. -/
  category : o.compose.Valid
  /-- Identity action. -/
  unit : ∀ i a, o.act (o.compose.unit i) a = a
  /-- Action on every composable pair. -/
  mul : ∀ {i j k} (f : E i j) (g : E j k) a,
    o.act (o.compose.mul f g) a = o.act g (o.act f a)

/-- Formation distinguishes inputs even when they have the same Atom family. -/
theorem Valid.form_injective {o : Operations A E} (h : o.Valid) :
    Function.Injective o.formation.form :=
  Function.LeftInverse.injective h.formation

/-- At a generated object the three configuration entries are precisely
the membership, composition and identification queries on the input family. -/
theorem Valid.generated_config {o : Operations A E} (h : o.Valid) (F : Finset A) :
    o.formation.config (o.generated F) =
      (⟨fun a => a ∈ F, o.related F, o.identified F⟩ : Configuration A) :=
  h.formation _

/-- One independent membership query for every triple of a family and two Atoms. -/
def relation (A : Type u) : Rows (Finset A → A → A → Prop) :=
  (Rows.entries fun _ : Finset A × A × A => Prop).pack
    { toFun := fun r F a b => r (F, a, b)
      invFun := fun p q => p q.1 q.2.1 q.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- An arbitrary action is a typed graph on pairs of operations and Atoms. -/
def action (A : Type u) (E : I → I → Type u) : Rows (∀ i j, E i j → A → A) :=
  (Rows.graphs (fun q : I × I => E q.1 q.2 × A) (fun _ => A)).pack
    { toFun := fun p i j f a => p (i, j) (f, a)
      invFun := fun p q x => p q.1 q.2 x.1 x.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- All graphs are specified before testing support, category and action laws. -/
def entries (A : Type u) (E : I → I → Type u) : Rows (Operations A E) :=
  ((relation A).pair ((relation A).pair ((Formation.rows A I).pair
    ((Composition.rows E).pair (action A E))))).pack
    { toFun := fun t =>
        ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, fun {i j} => t.2.2.2.2 i j⟩
      invFun := fun o => (o.related, o.identified, o.formation, o.compose, @o.act)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Exact reconstruction of the second layer from the checked table outputs. -/
def rows (A : Type u) (E : I → I → Type u) : Rows {o : Operations A E // o.Valid} :=
  (entries A E).check Valid

end Operations

end SHIGURE.Reconstruction.Geometry
