import Formal.SHIGURE.Part7.LocalReconstruction.SheafGraphs

/-! # Reconstructing a carrier sheaf from finite transport tables (Theorem 22.2a)

## Implementation notes

For a fixed family of carriers each query specifies an arrow of the test
category together with input and output sections. Queries for distinct tests
can occur in the same finite table. Unique values form the transport maps.
We impose identity, composition and the matching-family equalizer, written
on these values. There is no ambient sheaf provided with a table.

We separate the site-independent calculation from the reduction of the
relative affine site to finite principal covers. Using sieves here permits
the same graph operations on the relative site of all test schemes.
-/

namespace SHIGURE.Reconstruction.SheafTables

open CategoryTheory Opposite

universe u v w

noncomputable section

variable {C : Type v} [Category.{w} C]

/-- Each restriction has its source, target and actual arrow as part of its name. -/
abbrev ArrowIndex (C : Type v) [Category.{w} C] :=
  Σ U : Cᵒᵖ, Σ V : Cᵒᵖ, U ⟶ V

/-- A simultaneous table of the transport graphs over the prescribed test carriers. -/
abbrev TransportTable (X : Cᵒᵖ → Type u) :=
  MapTable (fun a : ArrowIndex C => X a.1) (fun a => X a.2.1)

/-- The table conditions for transports, independent of the chosen topology. -/
structure Transport (X : Cᵒᵖ → Type u) where
  /-- Compatible graph samples on the entire family of tests. -/
  table : TransportTable X
  /-- The identity restriction returns the entire input section. -/
  unit (U : Cᵒᵖ) (x : X U) : table.apply ⟨U, U, 𝟙 U⟩ x = x
  /-- Sequential restrictions agree with direct restriction. -/
  comp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (x : X U) :
    table.apply ⟨U, W, f ≫ g⟩ x = table.apply ⟨V, W, g⟩ (table.apply ⟨U, V, f⟩ x)

namespace Transport

variable {X : Cᵒᵖ → Type u} (d : Transport X)

/-- Output on a single transport. -/
def value {U V : Cᵒᵖ} (f : U ⟶ V) : X U → X V := d.table.apply ⟨U, V, f⟩

/-- The transport equations turn the unique graph outputs into a presheaf. -/
def presheaf : Cᵒᵖ ⥤ Type u where
  obj := X
  map f := ↾d.value f
  map_id U := by ext x : 1; exact d.unit U x
  map_comp f g := by ext x : 1; exact d.comp f g x

/-- The map of the reconstructed presheaf is the singleton lookup. -/
theorem presheaf_map {U V : Cᵒᵖ} (f : U ⟶ V) (x : X U) :
    d.presheaf.map f x = d.value f x := rfl

/-- Record all finite graphs of an arbitrary presheaf. -/
def read (P : Cᵒᵖ ⥤ Type u) : Transport P.obj where
  table := MapTable.read (fun i : ArrowIndex C => P.map i.2.2)
  unit U x := by
    rw [MapTable.apply_read]
    exact FunctorToTypes.map_id_apply P x
  comp f g x := by
    rw [MapTable.apply_read, MapTable.apply_read, MapTable.apply_read]
    exact FunctorToTypes.map_comp_apply P f g x

/-- Simplify `(read P).value f x` to the restriction `P.map f x`. -/
@[simp] theorem value_read (P : Cᵒᵖ ⥤ Type u) {U V : Cᵒᵖ} (f : U ⟶ V) (x : P.obj U) :
    (read P).value f x = P.map f x :=
  MapTable.apply_read (fun i : ArrowIndex C => P.map i.2.2) ⟨U, V, f⟩ x

/-- The presheaf round trip is strict on objects and on every restriction arrow. -/
theorem presheaf_read (P : Cᵒᵖ ⥤ Type u) : (read P).presheaf = P := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro U V f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  ext x : 1
  exact value_read P f x

/-- Finite table compatibility makes pointwise values jointly injective. -/
theorem ext {d e : Transport X} (h : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) x, d.value f x = e.value f x) :
    d = e := by
  have ht : d.table = e.table := MapTable.ext fun ⟨_, _, f⟩ x => h f x
  cases d
  cases e
  cases ht
  rfl

/-- Simplify `read d.presheaf` to the transport tables `d`. -/
@[simp] theorem read_presheaf : read d.presheaf = d :=
  ext fun f x => value_read d.presheaf f x

end Transport

/-- Equalizer on a covering family closed under further restriction. The first
condition is matching on refinements, the second is unique global realization. -/
def Matching (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type u) : Prop :=
  ∀ ⦃U : C⦄ (S : Sieve U), S ∈ J U →
    ∀ x : ∀ ⦃V : C⦄ (f : V ⟶ U), S f → P.obj (op V),
      (∀ ⦃V W : C⦄ (f : V ⟶ U) (g : W ⟶ V) (h : S f),
        x (g ≫ f) (S.downward_closed h g) = P.map g.op (x f h)) →
      ∃! a : P.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U) (h : S f), P.map f.op a = x f h

/-- On an empty cover a single available section works, while no available section fails. -/
theorem matching_empty_cover (U : C) :
    Matching (GrothendieckTopology.discrete C) ((CategoryTheory.Functor.const Cᵒᵖ).obj Unit) ∧
    ¬ Matching (GrothendieckTopology.discrete C) ((CategoryTheory.Functor.const Cᵒᵖ).obj Empty) := by
  constructor
  · intro V S hs x hx
    exact ⟨(), fun _ _ _ => @Subsingleton.elim Unit _ _ _,
      fun _ _ => @Subsingleton.elim Unit _ _ _⟩
  · intro h
    obtain ⟨a, _⟩ := h (⊥ : Sieve U) (Set.mem_univ _)
      (fun _ _ h => False.elim h) (fun _ _ _ _ h => False.elim h)
    exact Empty.elim a

/-- The refinement form of the equalizer and the general sheaf condition coincide. -/
theorem matching_iff (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ Type u) :
    Matching J P ↔ Presheaf.IsSheaf J P := by
  rw [isSheaf_iff_isSheaf_of_type]
  constructor
  · exact fun h _ S hs x hx => h S hs x ((Presieve.compatible_iff_sieveCompatible x).mp hx)
  · intro h U S hs x hx
    exact h S hs x ((Presieve.compatible_iff_sieveCompatible x).mpr hx)

/-- The independent data are test carriers and finite transport graphs satisfying
the equalizer property. Neither a sheaf nor a selected gluing is stored. -/
abbrev Carrier (J : GrothendieckTopology C) :=
  Σ X : Cᵒᵖ → Type u, {d : Transport X // Matching J d.presheaf}

namespace Carrier

variable {J : GrothendieckTopology C}

/-- Assemble using the transport equations and the existence and uniqueness of gluing. -/
def assemble (d : Carrier.{u} J) : Sheaf J (Type u) :=
  ⟨d.2.val.presheaf, (matching_iff _ _).mp d.2.property⟩

/-- Read any sheaf by testing its restrictions on all finite sets of queries. -/
def read (F : Sheaf J (Type u)) : Carrier.{u} J :=
  ⟨F.val.obj, Transport.read F.val, (matching_iff J _).mpr
    (by rw [Transport.presheaf_read]; exact F.cond)⟩

/-- Assembly leaves every test carrier unchanged. -/
theorem assemble_obj (d : Carrier.{u} J) (U : Cᵒᵖ) : (assemble d).val.obj U = d.1 U := rfl

/-- Assembly uses the actual graph transport for every test morphism. -/
theorem assemble_map (d : Carrier.{u} J) {U V : Cᵒᵖ} (f : U ⟶ V) (x : d.1 U) :
    (assemble d).val.map f x = d.2.val.value f x := rfl

/-- Sheaf equality is determined by the underlying presheaf. -/
theorem ext {F G : Sheaf J (Type u)} (h : F.val = G.val) : F = G := by
  cases F
  cases G
  cases h
  rfl

/-- Theorem 22.2a. Simplify `assemble (read F)` to the original sheaf `F`. -/
@[simp] theorem assemble_read (F : Sheaf J (Type u)) : assemble (read F) = F :=
  ext (Transport.presheaf_read F.val)

/-- Simplify `read (assemble d)` to the original carrier table `d`. -/
@[simp] theorem read_assemble (d : Carrier.{u} J) : read (assemble d) = d :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (Transport.read_presheaf d.2.val)))

/-- All carrier sheaves are recovered, with a specified inverse on table objects. -/
def equiv (J : GrothendieckTopology C) : Carrier.{u} J ≃ Sheaf J (Type u) :=
  ⟨assemble, read, read_assemble, assemble_read⟩

end Carrier

end

end SHIGURE.Reconstruction.SheafTables
