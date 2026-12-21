import Formal.SHIGURE.Part7.LocalReconstruction.ReadingTransport

/-! # Units, composition and interchange on local tables (§22.2)

## Implementation notes

The source of a composition comparison on tables is a composite
of two transports. Its counterpart on models uses a single transport.
The functor equalities identify those sources, including their actions
on morphisms. We therefore reindex a comparison at both ends before
applying the reading and assembly equations. Only the endpoint types
vary; the components of the original comparison are retained.
-/

noncomputable section
universe u v

namespace SHIGURE.Reconstruction.ReadingTransport

open CategoryTheory

variable {C D E L M N : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Category.{v} L] [Category.{v} M] [Category.{v} N]
    (e : Cat.of C ≅ Cat.of L) (d : Cat.of D ≅ Cat.of M) (b : Cat.of E ≅ Cat.of N)

/-- Changing the order of two functors on models gives the same square on tables. -/
theorem transport_square {A B : Type u} [Category.{v} A] [Category.{v} B]
    (a : Cat.of A ≅ Cat.of B) {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ A} {I : A ⥤ E}
    (h : F ⋙ G = H ⋙ I) :
    transport e d F ⋙ transport d b G = transport e a H ⋙ transport a b I := by
  rw [transport_comp, transport_comp, h]

section Reindex

variable {F G : C ⥤ D} {U V : L ⥤ M} (α : F ≅ G)
    (h : U = transport e d F) (k : V = transport e d G)

/-- Realize the same comparison at the two specified local functors. -/
def compare : U ≅ V :=
  eqToIso h ≪≫ cell e d α ≪≫ (eqToIso k).symm

/-- Simplification at unchanged endpoints removes the reindexing of a comparison. -/
@[simp] theorem compare_rfl : compare e d α rfl rfl = cell e d α := by
  simp only [compare, eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]

/-- Reading commutes with the comparison at the specified endpoints. -/
theorem reading_compare :
    HEq (Functor.isoWhiskerLeft e.hom.toFunctor (compare e d α h k))
      (Functor.isoWhiskerRight α d.hom.toFunctor) := by
  subst U V
  simpa only [compare_rfl] using
    reading_cell e d α

/-- Assembly commutes with the comparison at the specified endpoints. -/
theorem assembly_compare :
    HEq (Functor.isoWhiskerRight (compare e d α h k) d.inv.toFunctor)
      (Functor.isoWhiskerLeft e.inv.toFunctor α) := by
  subst U V
  simpa only [compare_rfl] using
    assembly_cell e d α

/-- A prescribed comparison compatible with assembly is unique. -/
theorem compare_unique (δ : U ≅ V)
    (hδ : HEq (Functor.isoWhiskerRight δ d.inv.toFunctor)
      (Functor.isoWhiskerLeft e.inv.toFunctor α)) :
    δ = compare e d α h k := by
  have h' := eq_of_heq (hδ.trans (assembly_compare e d α h k).symm)
  have z := congrArg (fun i => Functor.isoWhiskerRight i d.hom.toFunctor) h'
  change Functor.isoWhiskerRight δ (d.inv.toFunctor ⋙ d.hom.toFunctor) =
    Functor.isoWhiskerRight (compare e d α h k) (d.inv.toFunctor ⋙ d.hom.toFunctor) at z
  rw [backward] at z
  exact z

end Reindex

/-- A unit on coefficient changes induces the corresponding unit on tables. -/
def unit {F : C ⥤ C} (α : F ≅ 𝟭 C) : transport e e F ≅ 𝟭 L :=
  compare e e α rfl (transport_id e).symm

/-- A comparison between a composite and a direct change induces one on tables. -/
def composition {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (α : F ⋙ G ≅ H) :
    transport e d F ⋙ transport d b G ≅ transport e b H :=
  compare e b α (transport_comp e d b F G) rfl

/-- At the unit comparison only the target is identified with a new functor. -/
theorem unit_compare {F : C ⥤ C} (α : F ≅ 𝟭 C) :
    unit e α = compare e e α rfl (transport_id e).symm := rfl

/-- At a composition comparison the source is reindexed by cancellation in the middle. -/
theorem composition_compare {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (α : F ⋙ G ≅ H) :
    composition e d b α = compare e b α (transport_comp e d b F G) rfl := rfl

/-- Reading the composite uses the two original changes on their respective sorts. -/
theorem reading_composition {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (α : F ⋙ G ≅ H) :
    HEq (Functor.isoWhiskerLeft e.hom.toFunctor (composition e d b α))
      (Functor.isoWhiskerRight α b.hom.toFunctor) :=
  reading_compare e b α (transport_comp e d b F G) rfl

/-- Assembly recovers the given comparison for two changes. -/
theorem assembly_composition {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} (α : F ⋙ G ≅ H) :
    HEq (Functor.isoWhiskerRight (composition e d b α) b.inv.toFunctor)
      (Functor.isoWhiskerLeft e.inv.toFunctor α) :=
  assembly_compare e b α (transport_comp e d b F G) rfl

end SHIGURE.Reconstruction.ReadingTransport
