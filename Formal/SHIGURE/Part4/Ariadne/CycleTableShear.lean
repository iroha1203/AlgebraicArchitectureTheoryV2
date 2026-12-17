import Formal.SHIGURE.Part4.Ariadne.CycleClassData

/-! # Kernel, image and quotient for the shear of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

/-- The only displacement comes from the second coordinate. -/
theorem shear_change (a : A) : changeMap shear a = (-a.2,0) := by
  change (a.1 - (a.1 + a.2), a.2 - a.2) = _
  simp

/-- The kernel is the horizontal axis. -/
theorem shear_kernel : Fixed shear = LinearMap.ker (LinearMap.snd F F F) := by
  ext a
  rw [Fixed, LinearMap.mem_ker, shear_change, LinearMap.mem_ker]
  simp

/-- Every horizontal displacement occurs. -/
theorem shear_range :
    LinearMap.range (changeMap shear) = LinearMap.ker (LinearMap.snd F F F) := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨b,rfl⟩
    rw [shear_change]
    rfl
  · intro h
    refine ⟨(0,-a.1), ?_⟩
    rw [shear_change]
    exact Prod.ext (neg_neg _) h.symm

/-- The first coordinate identifies the fixed translations. -/
def shearFixed : Fixed shear ≃ₗ[F] F where
  toFun a := a.val.1
  invFun x := ⟨(x,0), by rw [shear_kernel]; exact LinearMap.mem_ker.mpr rfl⟩
  left_inv a := by
    have h := (show Fixed shear ≤ LinearMap.ker (LinearMap.snd F F F) from
      shear_kernel.le) a.property
    exact Subtype.ext (Prod.ext rfl (LinearMap.mem_ker.mp h).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The second coordinate classifies displacements. -/
def shearClasses : Classes shear ≃ₗ[F] F :=
  (Submodule.quotEquivOfEq _ _ shear_range).trans
    ((LinearMap.snd F F F).quotKerEquivOfSurjective fun y => ⟨(0,y),rfl⟩)

/-- The quotient coordinate evaluates to the vertical component. -/
theorem shear_project (a : A) : shearClasses (project shear a) = a.2 := rfl

end SHIGURE.Ariadne.RoundTrip
