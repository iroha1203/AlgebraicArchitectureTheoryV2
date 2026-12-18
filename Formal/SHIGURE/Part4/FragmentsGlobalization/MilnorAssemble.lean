import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorProduct

/-! # Surjectivity of the product comparison in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Arbitrary choices of stage cocycles give a product cocycle. -/
def assemble (i : ℤ) (x : ∀ n, Closed (D n) i) : Closed (productComplex D r) i := by
  refine ⟨(fun n => (x n).val),?_⟩
  change (productComplex D r).d i (i+1) _ = 0
  rw [productComplex_d]
  exact funext fun n => (x n).property

/-- Projection after assembly retains the representative, including its class. -/
theorem read_assemble (i : ℤ) (x : ∀ n, Closed (D n) i) (n : ℕ) :
    read D r i (project _ _ (assemble D r i x)) n = project (D n) i (x n) := by
  rw [read_project]
  rfl

/-- No compatibility is needed for a class of the full product. -/
theorem read_surjective (i : ℤ) : Function.Surjective (read D r i) := by
  intro y
  choose x hx using fun n => project_onto (D n) i (y n)
  exact ⟨project _ _ (assemble D r i x),funext fun n =>
    (read_assemble D r i x n).trans (hx n)⟩

end SHIGURE.Milnor
