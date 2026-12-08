import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointNormalizeSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointSquareOfGeometric
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCompatibility

/-! # The original refined overlap condition gives native compatibility -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent SemanticChanges RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F
local notation "A" => polynomialDescendedModel E rank d cover D

local notation "norm" => normalizedSharedEndpoint E rank d cover D F a

/-- Extend the original geometric squares to arbitrary tests first.
The actual source counits then normalize the very same test square. -/
theorem normalizedSharedEndpoint_compatible (L : SharedEndpointChartFamily E rank d cover D F a)
    (checks : PolynomialFixedEndpointPairwiseCompatible E rank d Cᵣ Dᵣ F a L) :
    EndpointNativeCoverCompatible Cᵣ (norm L) := by
  refine ⟨?_⟩
  intro s Y q i j p r hp hr
  have original := polynomialFixedEndpointSquare_of_geometric E rank d Cᵣ Dᵣ F a L
    checks s q (i := i) (j := j) p r hp hr
  exact normalizedSharedEndpoint_square E rank d cover D F a L s q (i := i) (j := j) p r hp hr original

end SHIGURE.PolynomialRealizations
