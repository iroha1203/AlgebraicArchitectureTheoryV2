import Formal.SHIGURE.Part4.HomologicalFoundations.BaseChain
import Formal.SHIGURE.Part4.HomologicalFoundations.BaseInteger
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! # The left vertex of the C.1 transitivity triangle -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory AlgebraicTopology PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

universe w

/-- Derived extension computed on the K-projective cochain model of C.1. -/
abbrev derivedBaseChange : CochainComplex (ModuleCat.{u} A) ℤ :=
  ((ModuleCat.extendScalars f.toRingHom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (Cotangent.cochain B)

/-- The first comparison after regrading. -/
def lowerCochainMap :
    (totalSequence f).X₁.extend ComplexShape.embeddingDownNat ⟶ derivedBaseChange f :=
  letI := baseAdditive f
  HomologicalComplex.extendMap (lowerComparison f) ComplexShape.embeddingDownNat ≫
    (extendMapIso (ModuleCat.extendScalars f.toRingHom) (Cotangent.full B)).hom

/-- The source model used for extension is K-projective, and extending it
gives the same derived object as the first total complex. -/
theorem lowerCochainMap_spec :
    (Cotangent.cochain B).IsKProjective ∧ QuasiIso (lowerCochainMap f) := by
  refine ⟨Cotangent.cochain_isKProjective B, ?_⟩
  haveI := lowerComparison_quasiIso f
  unfold lowerCochainMap
  infer_instance

/-- The first vertex, with its comparison induced by the projection
and the canonical cancellation of iterated scalar extension. -/
def lowerDerivedIso [HasDerivedCategory.{w} (ModuleCat.{u} A)] :
    DerivedCategory.Q.obj ((totalSequence f).X₁.extend ComplexShape.embeddingDownNat) ≅
      DerivedCategory.Q.obj (derivedBaseChange f) := by
  haveI := (lowerCochainMap_spec f).2
  exact asIso (DerivedCategory.Q.map (lowerCochainMap f))

end SHIGURE.Transitivity
