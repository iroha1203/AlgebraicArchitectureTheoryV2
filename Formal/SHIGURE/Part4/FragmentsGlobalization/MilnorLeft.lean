import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorMiddle

/-! # The inclusion of the first derived limit in (13.2) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Send each family of preceding stage classes through the inverse
product isomorphism and the second column. -/
def liftClasses (i : ℤ) :
    (cohomology D r (i-1)).Sections →ₗ[R] (totalComplex D r).homology i :=
  (connecting D r i).comp (productIso D r (i-1)).symm.toLinearMap

/-- Its kernel consists exactly of shift differences. -/
theorem lift_zero (i : ℤ) (x : (cohomology D r (i-1)).Sections) :
    liftClasses D r i x = 0 ↔ x ∈ LinearMap.range (cohomology D r (i-1)).phi := by
  let e := productIso D r (i-1)
  change connecting D r i (e.symm x) = 0 ↔ _
  rw [exact_connecting D r i (e.symm x)]
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨e t,?_⟩
    exact (read_shift D r (i-1) t).symm.trans
      ((congrArg e ht).trans (e.apply_symm_apply x))
  · rintro ⟨t,rfl⟩
    refine ⟨e.symm t,e.injective ?_⟩
    exact (read_shift D r (i-1) (e.symm t)).trans
      ((congrArg (cohomology D r (i-1)).phi (e.apply_symm_apply t)).trans
        (e.apply_symm_apply _).symm)

/-- The left map is defined on the actual cokernel of Appendix C.4. -/
def left (i : ℤ) :
    (cohomology D r (i-1)).L1 →ₗ[R] (totalComplex D r).homology i :=
  (LinearMap.range (cohomology D r (i-1)).phi).liftQ (liftClasses D r i)
    (fun x hx => (lift_zero D r i x).mpr hx)

/-- Every nonzero additional obstruction survives in total cohomology. -/
theorem left_injective (i : ℤ) : Function.Injective (left D r i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨y,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (cohomology D r (i-1)).phi) x
  exact fun h => (Submodule.Quotient.mk_eq_zero _).mpr ((lift_zero D r i y).mp h)

end SHIGURE.Milnor
