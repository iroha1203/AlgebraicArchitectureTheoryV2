import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafLocalization
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFreeCells
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSchemeCells
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheoryExample
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheorySubstitution
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationExamples

/-! # Nonflat transport and a noninvertible arrow in the actual restricted fibers -/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheoryExample

open AlgebraicGeometry CategoryTheory Opposite ArithmeticTheory
open SheafInterpretationExamples SheafPolynomialQuadraticExamples

/-- Proposition 7.9(4) fixture. The identity of the integer ring gives the initial coefficient
object for testing the restricted polynomial family. -/
def integers : Under (CommRingCat.of ℤ) := Under.mk (𝟙 (CommRingCat.of ℤ))

/-- Proposition 7.9(4) example. The quotient modulo two defines a nonflat coefficient arrow over the
integers for testing transport of arithmetic Laws. -/
def reduction : integers ⟶ Under.mk (CommRingCat.ofHom (Int.castRingHom (ZMod 2))) :=
  Under.homMk (CommRingCat.ofHom (Int.castRingHom (ZMod 2))) (Category.id_comp _)

/-- The two orders of reduction and iteration agree on the original quadratic model. -/
theorem reduction_square :
    ((source 16).free (Int.castRingHom (ZMod 2))).ι.map
        (((freeFamily ℤ).interchange reduction iterate).hom.app actual) =
      (polynomialCoefficientFamily.interchange reduction.right iterate.val).hom.app actual.obj :=
  freeFamily_interchange reduction iterate actual

/-- The structural map is the identity of the base scheme. -/
def integerScheme : (Over (Spec (CommRingCat.of ℤ)))ᵒᵖ := op (Over.mk (𝟙 base))

/-- Doubling holds on all test schemes of this nonlinear model. -/
def admitted : (specified 2).SchemeModels integerScheme := by
  refine ⟨quadratic, ?_⟩
  intro _
  change quadratic.str.SatisfiesLaw (specGlobalHom integerScheme.unop.hom).hom
    (ArithmeticSheafExample.law 2)
  rw [Subsingleton.elim (specGlobalHom integerScheme.unop.hom).hom (Int.castRingHom _)]
  exact (ArithmeticSheafExample.quadratic_law_iff 2).mpr ArithmeticSheafExample.positive

/-- The state collapse belongs to the full subcategory used by the family. -/
def admittedCollapse : admitted ⟶ admitted := ObjectProperty.homMk collapse

/-- Forgetting the Law through the full inclusion still reads the noninjective map. -/
theorem collapse_survives :
    ¬ Function.Injective (((LocallyFreePolynomialModels.evaluate base (𝟙 base)).map
      admittedCollapse.hom).hom.onSort ActualModelExamples.SortName.state) :=
  collapse_not_injective

end SHIGURE.PolynomialRealizations.ArithmeticTheoryExample
