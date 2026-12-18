import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleExact

/-! # The isomorphism in (12.8) (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite SiteCech
namespace Cohomology

/-- A family of cocycles with prescribed value on 01 and zero on 02 and 12. -/
def generator (a : ZMod 2) : Cycles := ⟨_,fill_closed a 0 0⟩

/-- The signed sum takes the expected value on these concrete cochains. -/
theorem generator_value (a : ZMod 2) : signed (generator a) = a := by
  change total (table.symm (table (fill a 0 0))) = _
  rw [table.symm_apply_apply]
  change a - 0 + 0 = a
  rw [sub_zero,add_zero]

/-- The sum descends through the native cohomology projection. -/
def read : H nerve M 1 →+ ZMod 2 :=
  (classOf nerve M 1).liftOfSurjective (classOf_surjective nerve M 1)
    ⟨signed,fun x => (exact_iff x).mp⟩

/-- Every representative computes the same signed sum. -/
theorem read_class (x : Cycles) : read (classOf nerve M 1 x) = signed x :=
  (classOf nerve M 1).liftOfRightInverse_comp_apply _
    (Function.rightInverse_surjInv (classOf_surjective nerve M 1))
    ⟨signed,fun x => (exact_iff x).mp⟩ x

/-- The second group in (12.8), including the chosen sign convention. -/
def iso : H nerve M 1 ≃+ ZMod 2 := by
  apply AddEquiv.ofBijective read
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro y h
    obtain ⟨x,rfl⟩ := classOf_surjective nerve M 1 y
    rw [read_class] at h
    exact (exact_iff x).mpr h
  · exact fun a => ⟨_,(read_class (generator a)).trans (generator_value a)⟩

end Cohomology

end SHIGURE.Triangle
