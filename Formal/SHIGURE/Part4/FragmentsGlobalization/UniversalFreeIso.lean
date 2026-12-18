import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalComparison
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalSigns

/-! # The full relative cotangent complex in the signed free bases -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra CategoryTheory CategoryTheory.Limits Dyadic

/-- Use the presentation scalar action on the module of forms. -/
local instance basisForms : Module A G.toExtension.CotangentSpace := formModule G

/-- The presentation basis in degree zero and the signed equations in degree one. -/
def basisIso : ∀ n, (Conormal.complex G.toExtension).X n ≅ (chain A).X n
  | 0 => G.cotangentSpaceBasis.repr.toModuleIso
  | 1 => conormalBasis.repr.toModuleIso
  | _+2 => Iso.refl _

/-- The two basis changes form an actual isomorphism of chain complexes. -/
def chainIso : Conormal.complex G.toExtension ≅ chain A := by
  refine HomologicalComplex.Hom.isoOfComponents basisIso ?_
  intro i j hij
  obtain rfl : j + 1 = i := hij
  cases j with
  | zero =>
    rw [chain_d,Conormal.complex_d]
    exact ModuleCat.hom_ext signed_d.symm
  | succ n =>
    have h : (Conormal.complex G.toExtension).d (n+1+1) (n+1) = 0 :=
      ChainComplex.of_d _ _ _ (n+1)
    have k : (chain A).d (n+1+1) (n+1) = 0 := ChainComplex.of_d _ _ _ (n+1)
    rw [h,k,comp_zero,zero_comp]

/-- The entire derived object is represented by the signed free two-term model. -/
def freeIso [HasDerivedCategory.{w} (ModuleCat.{0} A)] :
    DerivedCategory.Q.obj (Cotangent.cochain (CommAlgCat.of S A)) ≅
      DerivedCategory.Q.obj (K A) :=
  relativeIso ≪≫ DerivedCategory.Q.mapIso
    ((ComplexShape.embeddingDownNat.extendFunctor _).mapIso chainIso)

end SHIGURE.Universal
