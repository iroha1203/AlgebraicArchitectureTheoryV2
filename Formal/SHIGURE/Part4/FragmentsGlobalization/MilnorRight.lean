import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorFirst

/-! # The projection to the inverse limit in (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Read the first coordinate at each stage. Its cohomology classes
form a point of the kernel in Appendix C.4. -/
def right (i : ℤ) :
    (totalComplex D r).homology i →ₗ[R] (cohomology D r i).L :=
  ((read D r i).comp (first D r i)).codRestrict _
    (fun x => (compatible_iff D r i _).mp (shift_first D r i x))

/-- The stage formula retains the actual map of the total complex. -/
theorem right_apply (i : ℤ) (x : (totalComplex D r).homology i) (n : ℕ) :
    (right D r i x).val n = homologyMap (coordinate D r n) i
      (homologyMap (totalFst D r) i x) := rfl

/-- Every compatible family of classes comes from a total class. -/
theorem right_surjective (i : ℤ) : Function.Surjective (right D r i) := by
  intro x
  obtain ⟨y,hy⟩ := read_surjective D r i x.val
  have k : homologyMap (phiComplex D r) i y = 0 :=
    (compatible_iff D r i y).mpr (hy.symm ▸ x.property)
  obtain ⟨z,hz⟩ := (exact_shift D r i y).mp k
  exact ⟨z,Subtype.ext ((congrArg (read D r i) hz).trans hy)⟩

/-- Testing the kernel of the projection reduces to the first column. -/
theorem right_zero (i : ℤ) (x : (totalComplex D r).homology i) :
    right D r i x = 0 ↔ first D r i x = 0 := by
  rw [Subtype.ext_iff,← (read_injective D r i).eq_iff, map_zero]
  rfl

end SHIGURE.Milnor
