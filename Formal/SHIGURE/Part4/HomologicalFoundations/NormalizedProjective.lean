import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialResolution
import Formal.SHIGURE.Part4.HomologicalFoundations.FreeResolution
import Mathlib.AlgebraicTopology.DoldKan.Normalized

/-!
# Projectivity of normalized terms (C.1 and C.3)

Evaluate the splitting of the normalized chain complex in each degree.
This transfers projectivity of the simplicial terms to the normalized
terms and gives a projective resolution of the underlying module.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory AlgebraicTopology AlgebraicTopology.DoldKan Simplicial
universe u

/-- Each normalized module is a direct summand of the corresponding term. -/
def normalizedRetract {C : Type*} [Category* C] [Abelian C]
    (X : SimplicialObject C) (n : ℕ) :
    Retract (((normalizedMooreComplex C).obj X).X n) (X _⦋n⦌) where
  i := (inclusionOfMooreComplexMap X).f n
  r := (PInftyToNormalizedMooreComplex X).f n
  retract := HomologicalComplex.congr_hom (splitMonoInclusionOfMooreComplexMap X).id n

/-- Projectivity descends along the degreewise retraction. -/
theorem normalized_projective {C : Type*} [Category* C] [Abelian C]
    (X : SimplicialObject C) (n : ℕ) [Projective (X _⦋n⦌)] :
    Projective (((normalizedMooreComplex C).obj X).X n) where
  factors f e _ := by
    let t := normalizedRetract X n
    exact ⟨t.i ≫ Projective.factorThru (t.r ≫ f) e, by
      rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, t.retract,
        Category.id_comp]⟩

variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The algebra resolution normalized over k, with its original augmentation. -/
def moduleResolution : ProjectiveResolution (ModuleCat.of k A) where
  complex := complex A
  projective n := by
    letI := stage_free A n
    exact normalized_projective (modules A).left n
  π := augmentation A
  quasiIso := augmentation_quasiIso A

end SHIGURE.PolynomialResolution
