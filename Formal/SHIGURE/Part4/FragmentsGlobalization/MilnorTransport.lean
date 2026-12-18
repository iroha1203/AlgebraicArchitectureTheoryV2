import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorExact

/-! # Transporting the middle term along the comparison of Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ}
  (e : C ⟶ totalComplex D r) [QuasiIso e]

/-- The isomorphism used for the middle term of (13.2). -/
def identify (i : ℤ) : C.homology i ≃ₗ[R] (totalComplex D r).homology i :=
  (asIso (homologyMap e i)).toLinearEquiv

/-- The left map with the original cohomology as target. -/
def includeClass (i : ℤ) : (cohomology D r (i-1)).L1 →ₗ[R] C.homology i :=
  (identify D r e i).symm.toLinearMap.comp (left D r i)

/-- The family of stage classes of the original problem. -/
def restrictClass (i : ℤ) : C.homology i →ₗ[R] (cohomology D r i).L :=
  (right D r i).comp (identify D r e i).toLinearMap

/-- Transport the entire exactness statement, retaining the original maps. -/
theorem exact_original (i : ℤ) :
    Function.Exact (includeClass D r e i) (restrictClass D r e i) := by
  intro x
  let t := identify D r e i
  change right D r i (t x) = 0 ↔ ∃ y, t.symm (left D r i y) = x
  rw [exact_total D r i (t x)]
  exact exists_congr fun _ => t.symm_apply_eq.symm

end SHIGURE.Milnor
