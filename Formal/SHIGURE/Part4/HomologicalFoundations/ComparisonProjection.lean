import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedDifferential

/-!
# The map from the full cotangent complex to the standard presentation (C.1)

Use the inclusion of forms in degree zero and the difference of faces
in degree one. Exactness of the comparison with the relation module
ensures compatibility with the incoming differential from degree two.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory CategoryTheory.Limits PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The component in degree n of the map to the two-term complex. -/
def compareComponent : ∀ n, (full A).X n ⟶ (Conormal.complex (presentation A 0)).X n
  | 0 => ModuleCat.ofHom (zeroEquiv A).toLinearMap
  | 1 => ModuleCat.ofHom (toRelation A)
  | _+2 => 0

/-- The projection to the standard two-term conormal complex. -/
def compareStandard : full A ⟶ Conormal.complex (presentation A 0) where
  f := compareComponent A
  comm' := by
    rintro i j (rfl : j+1 = i)
    obtain _ | _ | j := j
    · rw [Conormal.complex_d]
      exact ModuleCat.hom_ext (LinearMap.ext (toRelation_d A))
    · rw [compareComponent, compareComponent, zero_comp]
      exact ModuleCat.hom_ext (LinearMap.ext fun w => (toRelation_d_two A w).symm)
    · rw [compareComponent, compareComponent, zero_comp, comp_zero]

/-- The degree-zero component is invertible before taking homology. -/
theorem compareStandard_zero : IsIso ((compareStandard A).f 0) :=
  (zeroEquiv A).toModuleIso.isIso_hom

/-- The degree-one component is the quotient map, hence epic. -/
theorem compareStandard_one : Epi ((compareStandard A).f 1) :=
  (ModuleCat.epi_iff_surjective _).mpr (toRelation_surjective A)

end SHIGURE.Cotangent
