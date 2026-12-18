import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRestriction

/-! # Theorem 13.5 with the hypotheses of Construction 13.4 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ} (p : ∀ n, C ⟶ D n)
  (hp : ∀ n, p (n+1) ≫ r n = p n)
variable (h : ∀ n q, Function.Surjective ((r n).f q))
  (hv : ∀ b, Exhaustion.Recovers (C.X b) (fun n => (D n).X b)
    (fun n => (r n).f b) (fun n => (p n).f b))

/-- The sequence in (13.2) with the canonical comparison and the
original cohomology as its middle term. -/
def milnor (i : ℤ) : ShortComplex (ModuleCat.{v} R) := by
  haveI := original_quasi D r p hp h hv
  exact originalSequence D r (toTotal D r p hp) i

/-- Theorem 13.5 in every integer degree. -/
theorem milnor_exact (i : ℤ) : (milnor D r p hp h hv i).ShortExact := by
  haveI := original_quasi D r p hp h hv
  exact short_original D r (toTotal D r p hp) i

/-- The epimorphism of the exact sequence is the original restriction. -/
theorem milnor_apply (i : ℤ) (x : C.homology i) (n : ℕ) :
    ((milnor D r p hp h hv i).g x).val n = homologyMap (p n) i x := by
  haveI := original_quasi D r p hp h hv
  exact restriction_apply D r p hp i x n

end SHIGURE.Milnor
