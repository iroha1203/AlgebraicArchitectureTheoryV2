import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestSections

/-! # The base coefficient line on an arbitrary scheme test

## Implementation notes

Tilde of the base ring is the unit sheaf. Its canonical pullback
identification sends the section of the original element one to the new
one. Every element of the scalar-extended line is a pure tensor with one
on the right. These two observations give the needed bijectivity result.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}

/-- The coefficient line in the original category of modules. -/
abbrev line (R : Type u) [CommRing R] : ModuleCat.{u} R := ModuleCat.of R R

/-- Coordinates on the pulled unit module are the original global functions. -/
def unitCoordinates (f : Y ⟶ X) :
    ((Scheme.Modules.pullback f).obj (unitModule X)).val.obj (op ⊤) ≃ₗ[Γ(Y, ⊤)] Γ(Y, ⊤) :=
  LinearEquiv.ofLinear ((unitModulePullbackIso f).hom.val.app (op ⊤)).hom
    ((unitModulePullbackIso f).inv.val.app (op ⊤)).hom
    (by
      apply LinearMap.ext
      intro x
      exact congrArg (fun a => a.val.app (op ⊤) x) (unitModulePullbackIso f).inv_hom_id)
    (by
      apply LinearMap.ext
      intro x
      exact congrArg (fun a => a.val.app (op ⊤) x) (unitModulePullbackIso f).hom_inv_id)

/-- Pulling a function as a section is its ordinary image under the scheme map. -/
theorem unitCoordinates_apply (f : Y ⟶ X) (r : Γ(X, ⊤)) :
    unitCoordinates f (pullUnit f (unitModule X) r) = f.appTop r := by
  have e := unitModulePullbackIso_homEquiv f
  rw [Adjunction.homEquiv_unit] at e
  exact congrArg (fun a => a.val.app (op ⊤) r) e

/-- The normalized coordinate comparison for the original coefficient line. -/
def lineCoordinates (g : X ⟶ Spec (.of R)) :
    Sections g (line R) ≃ₗ[testAlgebra g] testAlgebra g :=
  unitCoordinates g

/-- The section supplied by the original coefficient one has value one. -/
theorem lineCoordinates_one (g : X ⟶ Spec (.of R)) :
    lineCoordinates g (testSection g (line R) (1 : R)) = 1 := by
  change unitCoordinates g (pullUnit g (unitModule _) ((Scheme.ΓSpecIso (.of R)).inv 1)) = _
  rw [unitCoordinates_apply, map_one, map_one]

/-- All scalar tensors on the coefficient line are read by the canonical right unitor. -/
theorem lineCoordinates_sectionMap (g : X ⟶ Spec (.of R)) (x : testAlgebra g ⊗[R] R) :
    lineCoordinates g (sectionMap g (line R) x) = TensorProduct.rid R (testAlgebra g) x := by
  obtain ⟨s, rfl⟩ := (TensorProduct.rid R (testAlgebra g)).symm.surjective x
  rw [LinearEquiv.apply_symm_apply, TensorProduct.rid_symm_apply, sectionMap_tmul,
    map_smul, lineCoordinates_one, smul_eq_mul, mul_one]

/-- Over any scheme test the comparison is bijective on the coefficient line. -/
theorem line_bijective (g : X ⟶ Spec (.of R)) :
    Function.Bijective (sectionMap g (line R)) := by
  constructor
  · intro x y h
    apply (TensorProduct.rid R (testAlgebra g)).injective
    rw [← lineCoordinates_sectionMap, ← lineCoordinates_sectionMap, h]
  · intro y
    refine ⟨lineCoordinates g y ⊗ₜ[R] (1 : R), (lineCoordinates g).injective ?_⟩
    rw [sectionMap_tmul, map_smul, lineCoordinates_one, smul_eq_mul, mul_one]

end

end SHIGURE.Reconstruction.ProjectiveTests
