import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProduct

/-! # Injectivity of the product comparison in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- The product inclusion of differential images is onto the product of
the stage images, by choosing one primitive for each component. -/
theorem read_injective (i : ℤ) : Function.Injective (read D r i) := by
  intro a b h
  obtain ⟨x,rfl⟩ := project_onto (productComplex D r) i a
  obtain ⟨y,rfl⟩ := project_onto (productComplex D r) i b
  have pointwise (n : ℕ) : ∃ z : (D n).X (i-1), (D n).d (i-1) i z = x.val n - y.val n := by
    have k := congrFun h n
    rw [read_project,read_project,project_eq _ i (i-1) (sub_add_cancel i 1)] at k
    exact k
  choose z hz using pointwise
  rw [project_eq _ i (i-1) (sub_add_cancel i 1)]
  refine ⟨z,?_⟩
  have hd (j k : ℤ) (e : j+1 = k) :
      (productComplex D r).d j k = ModuleCat.ofHom (productD D r j k) := by
    subst k
    exact productComplex_d _ _ _
  rw [hd _ _ (sub_add_cancel i 1)]
  exact funext hz

end SHIGURE.Milnor
