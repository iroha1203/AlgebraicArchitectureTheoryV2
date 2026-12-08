import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalNormalizedSharedEndpoint

/-! # The normalized chart uses the actual source counit on each carrier -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent SemanticChanges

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

/-- Normalization has the source counit as its forward left factor,
with the independently prescribed target pulled back along the same chart. -/
theorem normalizedSharedEndpoint_hom (L : SharedEndpointChartFamily E rank d cover D F a)
    (i : (Cᵣ).I₀) (s : sig.SortType) :
    ((normalizedSharedEndpoint E rank d cover D F a L i).onSort s).hom =
      (sharedEndpointRefinedSourceCounit E rank d cover D F i).hom.onSort s ≫ ((L i).onSort s).hom :=
  conjugateFixedEndpointSource_hom (sharedEndpointRefinedSourceCounit E rank d cover D F i) (L i) s

end SHIGURE.PolynomialRealizations
