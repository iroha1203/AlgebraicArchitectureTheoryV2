import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! # Inverting assembly with a specified reading on objects (§22.2)

## Implementation notes

Fully faithful assembly already contains an explicit inverse on each Hom.
The inverse functor should use the prescribed finite tables on objects. A
generic choice of representatives of isomorphism classes would obscure both
the entries and the comparison with restrictions. We use mathlib's
`Functor.FullyFaithful` directly, and transport each endpoint along the
proved object round trip. The two transports disappear upon assembly.
-/

universe u v w z

namespace SHIGURE.Reconstruction.ReadingFunctor

open CategoryTheory

variable {L : Type u} [Category.{v} L] {C : Type w} [Category.{z} C]
variable {A : L ⥤ C} (p : A.FullyFaithful) (N : C → L)
  (recover : ∀ X, A.obj (N X) = X)

/-- Read a comparison by taking the preimage with the two recorded endpoints.
This works in different object and Hom universes. -/
def reading : C ⥤ L where
  obj := N
  map {X Y} f := p.preimage (eqToHom (recover X) ≫ f ≫ eqToHom (recover Y).symm)
  map_id X := by
    apply p.map_injective
    simp only [p.map_preimage, A.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  map_comp f g := by
    apply p.map_injective
    simp only [p.map_preimage, A.map_comp, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

/-- The comparison read back after assembly is the original arrow with
the prescribed endpoint equalities. -/
theorem map {X Y : C} (f : X ⟶ Y) :
    A.map ((reading p N recover).map f) =
      eqToHom (recover X) ≫ f ≫ eqToHom (recover Y).symm :=
  p.map_preimage _

/-- One object round trip suffices for recovery on arrows of the native category. -/
theorem reading_assembly : reading p N recover ⋙ A = 𝟭 C :=
  CategoryTheory.Functor.ext recover (fun _ _ f => map p N recover f)

/-- The reverse object round trip forces the reverse composite functor as well. -/
theorem assembly_reading (back : ∀ X, N (A.obj X) = X) :
    A ⋙ reading p N recover = 𝟭 L := by
  refine CategoryTheory.Functor.ext back ?_
  intro X Y f
  apply p.map_injective
  rw [Functor.comp_map, map, A.map_comp, A.map_comp, eqToHom_map, eqToHom_map]
  rfl

/-- An isomorphism of the actual categories, retaining the supplied assembly
on all comparisons and the specified reading on objects. -/
def iso {L : Type u} [Category.{v} L] {C : Type u} [Category.{v} C]
    {A : L ⥤ C} (p : A.FullyFaithful) (N : C → L)
    (recover : ∀ X, A.obj (N X) = X) (back : ∀ X, N (A.obj X) = X) :
    Cat.of C ≅ Cat.of L where
  hom := (reading p N recover).toCatHom
  inv := A.toCatHom
  hom_inv_id := Cat.ext (reading_assembly p N recover)
  inv_hom_id := Cat.ext (assembly_reading p N recover back)

end SHIGURE.Reconstruction.ReadingFunctor
