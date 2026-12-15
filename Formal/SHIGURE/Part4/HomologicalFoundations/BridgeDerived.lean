import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Formal.SHIGURE.Part4.HomologicalFoundations.BridgeCompare
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective

/-! # Identifying the middle vertex in the derived category (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Bridge
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open AlgebraicTopology
universe w
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Normalize the target to obtain the cotangent complex of A over k. -/
def normalized : source f ⟶ Cotangent.full A :=
  compare f ≫
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := Cotangent.forms A)).symm.hom

/-- Normalization preserves the second comparison. -/
theorem normalized_quasiIso : QuasiIso (normalized f) := by
  haveI := compare_quasiIso f
  haveI := (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := Cotangent.forms A)).symm.quasiIso_hom
  unfold normalized
  infer_instance

/-- Invert the comparison to the middle term and follow it by the
comparison to the normalized absolute cotangent complex. -/
def absoluteDerivedIso [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    DerivedCategory.Q.obj ((totalSequence f).X₂.extend ComplexShape.embeddingDownNat) ≅
      DerivedCategory.Q.obj (Cotangent.cochain A) := by
  haveI := middle_quasiIso f
  haveI := normalized_quasiIso f
  exact (asIso (DerivedCategory.Q.map
    (HomologicalComplex.extendMap (middle f) ComplexShape.embeddingDownNat))).symm ≪≫
    asIso (DerivedCategory.Q.map
      (HomologicalComplex.extendMap (normalized f) ComplexShape.embeddingDownNat))

end SHIGURE.Transitivity.Bridge
