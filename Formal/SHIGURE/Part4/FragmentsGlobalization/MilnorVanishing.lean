import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorShort
import Formal.SHIGURE.Part4.HomologicalFoundations.MittagLeffler

/-! # Vanishing of the additional obstruction in Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)
variable {C : CochainComplex (ModuleCat.{v} R) ℤ}
  (e : C ⟶ totalComplex D r) [QuasiIso e]

/-- The condition concerns images in cohomology, not the cochain terms. -/
theorem vanishes (i : ℤ) (h : MittagLeffler
    (M := fun n => (cohomology D r (i-1)).obj n) (cohomology D r (i-1)).step) :
    Subsingleton (cohomology D r (i-1)).L1 :=
  limOne_subsingleton _ h

/-- In this case all cohomology classes are detected by their projections,
and each compatible family is attained exactly once. -/
theorem detected_iff (i : ℤ) :
    Function.Bijective (restrictClass D r e i) ↔ Subsingleton (cohomology D r (i-1)).L1 := by
  have ex := exact_original D r e i
  constructor
  · intro b
    have mono : Function.Injective (includeClass D r e i) :=
      (identify D r e i).symm.injective.comp (left_injective D r i)
    exact ⟨fun x y => mono (b.1 ((ex.apply_apply_eq_zero x).trans
      (ex.apply_apply_eq_zero y).symm))⟩
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).mpr ?_,
      (right_surjective D r i).comp (identify D r e i).surjective⟩
    intro x hx
    obtain ⟨y,rfl⟩ := (ex x).mp hx
    rw [h.elim y 0,map_zero]

/-- Under the Mittag–Leffler condition the right arrow is an isomorphism. -/
theorem detected (i : ℤ) (h : MittagLeffler
    (M := fun n => (cohomology D r (i-1)).obj n) (cohomology D r (i-1)).step) :
    Function.Bijective (restrictClass D r e i) :=
  (detected_iff D r e i).mpr (vanishes D r i h)

end SHIGURE.Milnor
