import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAtlasSections
import Formal.SHIGURE.Part2.Schemes.AlgebraSectionsComparison

/-! # Independence of the actual original Law algebra from its atlas

The same original models give the section equivalence on every test. Its
proved normalized naturality feeds the actual B.7 and Yoneda construction;
no algebra or scheme comparison is assumed as an additional premise.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualOnStack

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor

universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)
    (atlas' : CommonSplittingAtlas P) (hA' : atlas'.IsValid)

/-- The reconstructed Law algebras of two valid common atlases are
isomorphic as actual algebra sheaves on every original test scheme. -/
def originalLawAlgebraAtlasIso (T : CoGrothendieck F) :
    ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf ≅
      ((originalLawAlgebra P valid atlas' hA').algebra T).algebraSheaf :=
  (originalLawAlgebra P valid atlas hA).sectionsComparisonAlgebraIso
    (originalLawAlgebra P valid atlas' hA')
    (originalLawSectionsAtlasEquiv P valid atlas hA atlas' hA')
    (fun b p q r equal s => originalLawSectionsAtlasEquiv_normalized
      P valid atlas hA atlas' hA' b p q r equal s) T

end SHIGURE.StackQuantities.ResidualOnStack
