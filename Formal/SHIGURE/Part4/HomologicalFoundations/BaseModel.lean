import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedMap
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-! # The base change of the C.1 model

## Implementation notes

The normalized complex is projective term by term and bounded above in
cohomological grading. Scalar extension therefore computes derived scalar
extension on this representative. Dold–Kan compares the unnormalized
terms by a homotopy equivalence, so no preservation of kernels by scalar
extension is needed.
-/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory AlgebraicTopology PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Extension of scalars is additive even without a flatness hypothesis. -/
theorem baseAdditive : (ModuleCat.extendScalars.{u,u,u} f.toRingHom).Additive where
  map_add := by
    intro X Y u v
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    simp [ModuleCat.ExtendScalars.map_tmul, TensorProduct.tmul_add]

attribute [local instance] baseAdditive

/-- Extension of scalars on the projective representative of L_{B/k}. -/
abbrev baseChangeModel : ChainComplex (ModuleCat.{u} A) ℕ :=
  ((ModuleCat.extendScalars f.toRingHom).mapHomologicalComplex (ComplexShape.down ℕ)).obj
    (Cotangent.full B)

/-- Project to the normalized summand, then commute normalization
with the additive extension of scalars. -/
def baseNormalize :
    (alternatingFaceMapComplex _).obj
      (Cotangent.forms B ⋙ ModuleCat.extendScalars f.toRingHom) ⟶ baseChangeModel f :=
  (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := Cotangent.forms B ⋙ ModuleCat.extendScalars f.toRingHom)).symm.hom ≫
      (normalizedMapIso (ModuleCat.extendScalars f.toRingHom) (Cotangent.forms B)).inv

/-- Normalization after changing coefficients loses no homology. -/
theorem baseNormalize_quasiIso : QuasiIso (baseNormalize f) := by
  unfold baseNormalize
  haveI := (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := Cotangent.forms B ⋙ ModuleCat.extendScalars f.toRingHom)).symm.quasiIso_hom
  infer_instance

end SHIGURE.Transitivity
