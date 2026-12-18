import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorQuasi
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionLimit

/-! # Comparison from the original problem in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ} (p : ∀ n, C ⟶ D n)
  (hp : ∀ n, p (n+1) ≫ r n = p n)

/-- The canonical map exists before any check on transition maps. -/
def toTotal : C ⟶ totalComplex D r :=
  Exhaustion.comparison r p hp ≫ limitToTotal D r

/-- The comparison uses the given projections with a zero second column. -/
theorem toTotal_apply (i : ℤ) (x : C.X i) :
    (toTotal D r p hp).f i x =
      ((fun n => (p n).f i x), (0 : Terms D r (i-1))) := rfl

/-- Theorem 13.5 for a complex identified with the limit by the given maps. -/
theorem original_quasi (h : ∀ n q, Function.Surjective ((r n).f q))
    (hv : ∀ b, Exhaustion.Recovers (C.X b) (fun n => (D n).X b)
      (fun n => (r n).f b) (fun n => (p n).f b)) :
    QuasiIso (toTotal D r p hp) := by
  rw [toTotal,← Exhaustion.limitIso_hom r p hp hv]
  haveI := quasi D r h
  infer_instance

end SHIGURE.Milnor
