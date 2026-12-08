import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointDatum
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOriginalCoverEndpointReader

/-! # Normalize refined charts on the original descended source -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)
  (a : Interpretation (equationTheory E) U) (τ : equationTheory E ≅ U)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F τ
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F τ
local notation "A" => polynomialDescendedModel E rank d cover D

/-- The complete refined chart maps have the actual refined datum as source
and the prescribed fixed global model pulled back along the actual frame cover. -/
abbrev SharedEndpointChartFamily :=
  ∀ i : (Cᵣ).I₀, SheafPolynomialEndpointIso a ((Dᵣ).obj i) (F.pullback ((Cᵣ).f i))

/-- Normalize only the source, along the composite of the actual coarse
counit and actual pullback composition. -/
def normalizedSharedEndpoint (L : SharedEndpointChartFamily E rank d cover D F a τ) (i : (Cᵣ).I₀) :
    SheafPolynomialEndpointIso a ((A).pullback ((Cᵣ).f i)) (F.pullback ((Cᵣ).f i)) :=
  SheafPolynomialEndpointIso.conjugateByModelIso
    (sharedEndpointRefinedSourceCounit E rank d cover D F τ i) (Iso.refl _) (L i)

/-- The original refined chart is recovered with both of its actual carrier arrows. -/
theorem normalizedSharedEndpoint_recovers (L : SharedEndpointChartFamily E rank d cover D F a τ)
    (i : (Cᵣ).I₀) :
    SheafPolynomialEndpointIso.conjugateByModelIso
      (sharedEndpointRefinedSourceCounit E rank d cover D F τ i).symm (Iso.refl _)
      (normalizedSharedEndpoint E rank d cover D F a τ L i) = L i :=
  SheafPolynomialEndpointIso.conjugateByModelIso_symm
    (sharedEndpointRefinedSourceCounit E rank d cover D F τ i) (Iso.refl _) (L i)

end SHIGURE.PolynomialRealizations
