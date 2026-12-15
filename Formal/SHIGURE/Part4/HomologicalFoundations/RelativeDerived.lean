import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeZero
import Formal.SHIGURE.Part4.HomologicalFoundations.RelativeNormal
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! # The right vertex of the transitivity triangle (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open AlgebraicTopology
universe w

/-- The map from the relative total complex to the full cotangent complex
of the original B-algebra A. -/
def relativeComparison : (totalSequence f).X₃ ⟶ Cotangent.full (overBase f) :=
  relativeProjection f ≫ ((alternatingFaceMapComplex _).mapIso (relativeFormsIso f)).hom ≫
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := Cotangent.forms (overBase f))).symm.hom

/-- Comparison on the right of the C.1 short exact sequence, with no
flatness or finiteness hypothesis on either ring map. -/
theorem relativeComparison_quasiIso : QuasiIso (relativeComparison f) := by
  haveI := relativeProjection_quasiIso f
  haveI := (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := Cotangent.forms (overBase f))).symm.quasiIso_hom
  unfold relativeComparison
  infer_instance

/-- The right vertex is the relative cotangent complex in the derived category. -/
def relativeDerivedIso [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    DerivedCategory.Q.obj ((totalSequence f).X₃.extend ComplexShape.embeddingDownNat) ≅
      DerivedCategory.Q.obj (Cotangent.cochain (overBase f)) := by
  haveI := relativeComparison_quasiIso f
  exact asIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap (relativeComparison f) ComplexShape.embeddingDownNat))

end SHIGURE.Transitivity
