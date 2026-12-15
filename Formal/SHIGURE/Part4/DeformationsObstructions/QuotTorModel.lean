import Formal.SHIGURE.Part4.DeformationsObstructions.QuotTorCriterion
import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedQuotient

/-!
# Derived intersections of two ideals (Theorem 12.9)

Implementation notes. Use the free resolution by elements of Appendix C.3
in the first variable. Compare the target of the extended augmentation
with the single cochain complex by mathlib's extension isomorphism.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory MonoidalCategory HomologicalComplex DerivedTensor

universe u
variable {R : Type u} [CommRing R] (I J : Ideal R)

/-- A classical quotient viewed as a module over the ambient ring. -/
abbrev factor := ModuleCat.of R (R ⧸ I)

/-- The tensor of the free resolution with the second quotient. -/
abbrev chains := model (resolution (factor I)) (factor J)

/-- Derived intersection in the grading of (12.4). -/
abbrev derived : CochainComplex (ModuleCat.{u} R) ℤ :=
  (chains I J).extend ComplexShape.embeddingDownNat

/-- Identify the ordinary tensor via the algebra isomorphism of Appendix C.3. -/
def ordinary : (tensorLeft (factor I)).obj (factor J) ≅ factor (I ⊔ J) :=
  (PolynomialResolution.quotientTensorEquiv I J).toLinearEquiv.toModuleIso

/-- The extended target is the classical intersection in degree zero. -/
def classicalIso :
    ((ChainComplex.single₀ _).obj (factor (I ⊔ J))).extend ComplexShape.embeddingDownNat ≅
      (single _ (ComplexShape.up ℤ) 0).obj (factor (I ⊔ J)) :=
  extendSingleIso ComplexShape.embeddingDownNat _ 0 0 rfl

/-- Augmentation to the classical intersection in the cohomological grading. -/
def comparison : derived I J ⟶ (single _ (ComplexShape.up ℤ) 0).obj (factor (I ⊔ J)) :=
  coaugment (resolution (factor I)) (ordinary I J) ≫ (classicalIso I J).hom

/-- Formula (12.4), including the Tor identification for j = 0. -/
def negative (j : ℕ) :
    (derived I J).homology (-(j : ℤ)) ≅ tor (factor I) (factor J) j :=
  (chains I J).extendHomologyIso ComplexShape.embeddingDownNat (j := j) rfl ≪≫
    (torIso (resolution (factor I)) (factor J) j).symm

/-- The criterion for the augmentation to the classical intersection in 12.9. -/
theorem comparison_iff :
    QuasiIso (comparison I J) ↔ ∀ n : ℕ, Limits.IsZero (tor (factor I) (factor J) (n+1)) := by
  rw [comparison, quasiIso_iff_comp_right _ (classicalIso I J).hom, coaugment_iff]

/-- The classical comparison always induces an isomorphism on H⁰. -/
theorem comparison_zero : QuasiIsoAt (comparison I J) 0 := by
  haveI : QuasiIsoAt (coaugment (resolution (factor I)) (ordinary I J)) 0 :=
    (quasiIsoAt_extendMap_iff _ ComplexShape.embeddingDownNat (j := 0) rfl).mpr
      (augment_at_zero _ _)
  unfold comparison
  infer_instance

/-- Formula (12.4) at zero, induced by the comparison itself. -/
def zero : (derived I J).homology 0 ≅ factor (I ⊔ J) := by
  letI := comparison_zero I J
  exact isoOfQuasiIsoAt (comparison I J) 0 ≪≫ singleObjHomologySelfIso _ 0 _

end SHIGURE.LawIntersection
