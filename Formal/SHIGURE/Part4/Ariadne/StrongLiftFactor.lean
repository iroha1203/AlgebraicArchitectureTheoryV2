import Formal.SHIGURE.Part4.Ariadne.StrongLiftData

/-! # Factorization over a fixed arrow in Setting 11.1

## Implementation notes

Use the mathlib universal property with the target of each lift fixed.
Only two factors with the same projected arrow can be cancelled here.
There is no epimorphism assumption in the total category.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory
universe u v w t i j
variable {E : Type u} [Category.{v} E] {B : Type w} [Category.{t} B]
  {D : Type i} [Category.{j} D] {X Y Z : E}

namespace Strong
variable {F : E ⥤ B} {l : X ⟶ Y}

/-- The strong universal property over a prescribed arrow. -/
theorem factor (hl : Strong F l) (g : X ⟶ Z) (u : F.obj Y ⟶ F.obj Z)
    (e : F.map g = F.map l ≫ u) : ∃! h : Y ⟶ Z, F.map h = u ∧ l ≫ h = g := by
  haveI : F.IsHomLift (F.map l ≫ u) g := by rw [← e]; infer_instance
  obtain ⟨h, ⟨hh, he⟩, huniq⟩ := hl.universal_property' u g
  refine ⟨h, ⟨(IsHomLift.eq_of_isHomLift F u h).symm, he⟩, ?_⟩
  rintro k ⟨hk, hk'⟩
  exact huniq k ⟨by rw [← hk]; infer_instance, hk'⟩

/-- Cancellation in one projected hom fiber. -/
theorem cancel (hl : Strong F l) {f g : Y ⟶ Z}
    (h : F.map f = F.map g) (e : l ≫ f = l ≫ g) : f = g :=
  (factor hl (l ≫ g) (F.map g) (F.map_comp l g)).unique ⟨h, e⟩ ⟨rfl, rfl⟩

/-- Strong edges compose along a path. -/
theorem comp (hl : Strong F l) {k : Y ⟶ Z} (hk : Strong F k) : Strong F (l ≫ k) := by
  unfold Strong
  rw [F.map_comp]
  exact Functor.IsStronglyCocartesian.comp F

/-- Changing the target by an isomorphism preserves strong lifts. -/
theorem iso (F : E ⥤ B) (a : X ≅ Y) : Strong F a.hom := by
  unfold Strong
  infer_instance

end Strong
end SHIGURE.Ariadne
