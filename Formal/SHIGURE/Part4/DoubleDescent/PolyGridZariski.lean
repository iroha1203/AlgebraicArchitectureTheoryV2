import Formal.SHIGURE.Part4.DoubleDescent.PolyGridComparison
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafZariski

/-! # Both descent orders on the original Zariski family in Theorem 10.6

## Implementation notes

Only change the proof of the covering property. The index, the
schemes and the maps of the given open cover are unchanged, so the
two reconstructions and the comparison have the same local markings.
-/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (O : Scheme.OpenCover.{v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- The open-cover case uses the original polynomial models at every chart. -/
theorem zariski_chart (A : Whole r b S U) (i : K.Index) (a : O.I₀) :
    (((coeffStage (arithmeticOpenFamily O) r b K).restrict.obj A).obj.obj i a) =
      (reduct (K.subset i) A).pullback (O.f a) := rfl

/-- Unique comparison of the two marked objects for a Zariski cover in Theorem 10.6. -/
theorem zariski_unique (X : Double (arithmeticOpenFamily O) r b K) :
    let F := arithmeticOpenFamily O
    ∃! g : (UC F r b K X).obj ≅ (CU F r b K X).obj,
      ((coeffStage F r b K).restrict.map g.hom).hom.app ≫
        (CU F r b K X).localIso.hom.hom.app = (UC F r b K X).localIso.hom.hom.app :=
  unique (arithmeticOpenFamily O) r b K X

end SHIGURE.PolyGrid
