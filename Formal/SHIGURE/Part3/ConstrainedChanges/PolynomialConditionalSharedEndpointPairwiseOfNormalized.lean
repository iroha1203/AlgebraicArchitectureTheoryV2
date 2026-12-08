import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointDenormalizeSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointPairwise
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarksPairwiseOfComm

/-! # Native normalized compatibility reflects to the original geometric overlaps -/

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
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e) (a : Interpretation (equationTheory E) U)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F

/-- Read the same normalized squares on the two actual pullback legs of the original refined datum. -/
theorem sharedEndpointPairwise_of_normalized (L : SharedEndpointChartFamily E rank d cover D F a)
    (compatible : EndpointNativeCoverCompatible Cᵣ (normalizedSharedEndpoint E rank d cover D F a L)) :
    PolynomialFixedEndpointPairwiseCompatible E rank d Cᵣ Dᵣ F a L :=
  ⟨fun s =>
    polynomialModuleMarksPairwise_of_comm Cᵣ (polynomialCarrierDescentData (equationTheory E) rank d Cᵣ Dᵣ s)
      ((fppfModuleComparison Cᵣ).obj
        ⟨F.str.carrier (a.onSort s), (F.carrierRank (a.onSort s)).1.quasiCoherent⟩)
      (fun i => ((L i).onSort s).hom)
      (fun {_} q {i j} p r hp hr =>
        normalizedSharedEndpoint_reflects_square E rank d cover D F a L s q (i := i) (j := j) p r hp hr
          (compatible.onSort s q (i := i) (j := j) p r hp hr))⟩

end SHIGURE.PolynomialRealizations
