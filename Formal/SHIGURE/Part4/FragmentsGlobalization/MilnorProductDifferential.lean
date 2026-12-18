import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorShift

/-! # Images and kernels of the product differential for (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- The differential may be written with either adjacent index fixed. -/
theorem product_d {j k : ℤ} (e : j+1 = k) :
    (productComplex D r).d j k = ModuleCat.ofHom (productD D r j k) := by
  subst k
  exact productComplex_d _ _ _

/-- The cycle condition on the product. -/
theorem product_closed {j k : ℤ} (e : j+1 = k) (x : Terms D r j) :
    x ∈ Closed (productComplex D r) j ↔ productD D r j k x = 0 := by
  subst k
  change (productComplex D r).d j (j+1) x = 0 ↔ _
  rw [productComplex_d]
  rfl

/-- Equality of classes expressed in the original coordinates. -/
theorem product_eq (i : ℤ) (x y : Closed (productComplex D r) i) :
    project _ i x = project _ i y ↔
      ∃ b : Terms D r (i-1), productD D r (i-1) i b = x.val - y.val := by
  rw [project_eq _ i (i-1) (sub_add_cancel i 1),product_d D r (sub_add_cancel i 1)]
  rfl

end SHIGURE.Milnor
