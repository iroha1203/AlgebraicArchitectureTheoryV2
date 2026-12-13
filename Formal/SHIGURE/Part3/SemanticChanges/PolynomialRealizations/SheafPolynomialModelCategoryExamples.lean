import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelCategory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBasicExamples

/-! # Collapse and rectangular maps in the polynomial sheaf category

Evaluation retains the supplied maps at every test scheme.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory
open SHIGURE.SemanticChanges

namespace SheafPolynomialBasicExamples
open ActualModelExamples

/-- The actual state collapse is a morphism of the fixed-theory sheaf model category. -/
def collapseHom (X : Scheme) : zeroModel X ⟶ zeroModel X :=
  SheafPolynomialHom.ofIdentityChange (collapseChange X)

/-- The positive noninvertible example retains the original collapse sheaf components. -/
@[simp] theorem collapseHom_onSort (X : Scheme) (s) :
    (collapseHom X).onSort s = collapseMaps X s := rfl

/-- The native arrow of the positive example reads every original point of every test. -/
theorem collapseHom_native_apply (X Y : Scheme) (g : Y ⟶ X) (s) (x) :
    ((collapseHom X).toNativeModelHom Y g).hom.onSort s x =
      (collapseMaps X).eval Y g s x := rfl

/-- The actual rectangular change inhabits the independently ranked whole Hom type. -/
def rectangularHom (X : Scheme) : SheafPolynomialHom (zeroModel X) (rectangularTarget X) :=
  SheafPolynomialHom.ofIdentityChange (rectangularChange X)

/-- The heterogeneous Hom retains the original rectangular state map and both shared identities. -/
@[simp] theorem rectangularHom_onSort (X : Scheme) (s) :
    (rectangularHom X).onSort s = rectangularMaps X s := rfl

/-- Its native model arrow retains the distinct endpoints and every actual test-point value. -/
theorem rectangularHom_native_apply (X Y : Scheme) (g : Y ⟶ X) (s) (x) :
    ((rectangularHom X).toNativeModelHom Y g).hom.onSort s x =
      (rectangularMaps X).eval Y g s x := rfl

end SheafPolynomialBasicExamples
end SHIGURE.PolynomialRealizations
