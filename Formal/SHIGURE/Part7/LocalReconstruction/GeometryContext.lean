import Formal.SHIGURE.Part7.LocalReconstruction.GeometryStructure
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRings
import Formal.SHIGURE.Part7.LocalReconstruction.SheafCarriers

/-! # Contexts, observable rings and readout (Example 22.2b)

## Implementation notes

The ring structures at distinct contexts need not coincide. Restriction
queries are typed by the two carriers and the actual arrow. The composition
test is contravariant, with no thinness hypothesis on the category.
The readout parameter covers both symbolic and object-dependent readings.
Where matching families have unique amalgamations the same restrictions
give the sheaf carrier reconstruction of Theorem 22.2a.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry

open CategoryTheory Opposite

/-- A homomorphism between two specified, possibly reconstructed rings. -/
abbrev RingArrow {X : Type u} {Y : Type v} (r : CommRing X) (s : CommRing Y) :=
  letI := r
  letI := s
  X →+* Y

/-- A ring isomorphism between specified rings. -/
abbrev RingIso {X : Type u} {Y : Type v} (r : CommRing X) (s : CommRing Y) :=
  letI := r
  letI := s
  X ≃+* Y

/-- The primitive input for a contravariant diagram and a family of readouts. -/
structure Context (K : Type u) {C : Type u} (E : C → C → Type u) (O : C → Type u) where
  /-- Context identities and compositions. -/
  compose : Composition E
  /-- Observable rings. -/
  ring : ∀ c, CommRing (O c)
  /-- Restriction along each actual context arrow. -/
  restrict : ∀ {x y}, E x y → RingArrow (ring y) (ring x)
  /-- All individual observable values. -/
  read : ∀ c, K → O c

namespace Context

variable {K C : Type u} {E : C → C → Type u} {O : C → Type u}

/-- Category, contravariance and readout tests. -/
structure Valid (d : Context K E O) : Prop where
  /-- The context names and arrows form a category. -/
  category : d.compose.Valid
  /-- Identity restriction on every element. -/
  unit : ∀ i x, d.restrict (d.compose.unit i) x = x
  /-- Contravariant composition on every element. -/
  mul : ∀ {i j k} (f : E i j) (g : E j k) x,
    d.restrict (d.compose.mul f g) x = d.restrict f (d.restrict g x)
  /-- The two ways of reading a value agree. -/
  natural : ∀ {i j} (f : E i j) k, d.restrict f (d.read j k) = d.read i k

/-- The restriction graphs are formed only after the ring operations pass their tests. -/
def restrictions (E : C → C → Type u) (r : ∀ c, CommRing (O c)) :
    Rows (∀ x y, E x y → RingArrow (r y) (r x)) :=
  Rows.family fun x => Rows.family fun y => Rows.family fun _ : E x y =>
    @RingData.hom (O y) (O x) (r y) (r x)

/-- Every observable and restriction is reconstructed independently. -/
def entries (K : Type u) (E : C → C → Type u) (O : C → Type u) : Rows (Context K E O) :=
  ((Composition.rows E).pair
    (((Rows.family fun c => RingData.rows (O c)).next
      (V := fun r => ∀ x y, E x y → RingArrow (r y) (r x))
      (restrictions E)).pair (Rows.graphs (fun _ => K) O))).pack
    { toFun := fun p => ⟨p.1, p.2.1.1, fun {x y} => p.2.1.2 x y, p.2.2⟩
      invFun := fun d => (d.compose, ⟨d.ring, @d.restrict⟩, d.read)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- All the conditions are imposed on recovered entries before constructing a presheaf. -/
def rows (K : Type u) (E : C → C → Type u) (O : C → Type u) :
    Rows {d : Context K E O // d.Valid} :=
  (entries K E O).check Valid

variable (d : Context K E O)

/-- The reconstructed diagram has the original observable carriers as its sections. -/
def presheaf (h : d.Valid) :
    letI := d.compose.category h.category
    Cᵒᵖ ⥤ Type u := by
  letI := d.compose.category h.category
  exact
    { obj := fun i => O i.unop
      map := fun f => ↾(d.restrict f.unop)
      map_id := fun i => by ext x : 1; exact h.unit i.unop x
      map_comp := fun f g => by ext x : 1; exact h.mul g.unop f.unop x }

section Sheaf

variable (h : d.Valid)

/-- The reconstructed observable transports recover every arrow of the diagram. -/
theorem recover_presheaf :
    letI := d.compose.category h.category
    (SheafTables.Transport.read (d.presheaf h)).presheaf = d.presheaf h := by
  letI := d.compose.category h.category
  exact SheafTables.Transport.presheaf_read _

/-- For a matching-family condition this is an actual table of a carrier sheaf. -/
def sheafRows :
    letI := d.compose.category h.category
    ∀ J : GrothendieckTopology C,
      SheafTables.Matching J (d.presheaf h) → SheafTables.Carrier.{u} J := by
  letI := d.compose.category h.category
  intro J matchings
  exact ⟨_, SheafTables.Transport.read (d.presheaf h), by
    rw [SheafTables.Transport.presheaf_read]
    exact matchings⟩

/-- Theorem 22.2a reconstructs the very same observable diagram on that site. -/
theorem recover_sheaf :
    letI := d.compose.category h.category
    ∀ (J : GrothendieckTopology C) (matchings : SheafTables.Matching J (d.presheaf h)),
      (SheafTables.Carrier.assemble (d.sheafRows h J matchings)).val = d.presheaf h := by
  letI := d.compose.category h.category
  intro J matchings
  exact d.recover_presheaf h

end Sheaf

end Context

end SHIGURE.Reconstruction.Geometry
