import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.EqToHom

/-! # Strict inversion for the gluing functor in (11.8)

## Implementation notes

Gluing gives a unique object, not just an isomorphism class. Use the
bijection on objects to transport each morphism along equalities before
lifting it by full faithfulness. This makes both composites equal to
identity functors, as needed for repeated elimination in Theorem 11.7.
-/

noncomputable section
namespace SHIGURE.Ariadne.Unify
open CategoryTheory
universe u v w t
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  (F : A ⥤ B) (h : Function.Bijective F.obj) (m : F.FullyFaithful)

/-- The exact object assigned by the inverse. -/
def restore (b : B) : A := (Equiv.ofBijective F.obj h).symm b

/-- Exact recovery of a family after gluing. -/
theorem put_restore (b : B) : F.obj (restore F h b) = b :=
  (Equiv.ofBijective F.obj h).apply_symm_apply b

/-- Strict inverse built from the two bijections. -/
def inverse : B ⥤ A where
  obj := restore F h
  map {a b} f := m.preimage (eqToHom (put_restore F h a) ≫ f ≫ eqToHom (put_restore F h b).symm)
  map_id b := by
    apply m.map_injective
    simp
  map_comp f g := by
    apply m.map_injective
    simp [Category.assoc]

/-- The coordinate functor sends each lifted arrow back to the given family. -/
theorem inverse_comp : inverse F h m ⋙ F = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (put_restore F h) ?_
  intro a b f
  exact m.map_preimage _

/-- Reassembly is also the identity on the original repairs and comparisons. -/
theorem comp_inverse : F ⋙ inverse F h m = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun a => (Equiv.ofBijective F.obj h).symm_apply_apply a) ?_
  intro a b f
  apply m.map_injective
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  exact m.map_preimage _

end SHIGURE.Ariadne.Unify
