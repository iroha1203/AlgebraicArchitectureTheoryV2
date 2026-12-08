import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointDatumComparison
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalOrdinaryEndpointCarrierSquare
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentComparison

/-! # The refined source counits commute with the original geometric transitions -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] [Finite sig.SortType]
  {I : Type u} (E : I → ActualPolynomialEquation sig)
  (rank : sig.SortType → ℕ) (d : SheafPolynomialDegreeBounds sig)
  {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  [Finite U.signature.SortType]
  {n : U.signature.SortType → ℕ} {e : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U n e)

local notation "Cᵣ" => sharedEndpointFrameCover E rank d cover D F
local notation "Dᵣ" => sharedEndpointRefinedData E rank d cover D F
local notation "A" => polynomialDescendedModel E rank d cover D

/-- The actual comparison of the original source with the refined datum
supplies the two counit components of its native module square. -/
theorem sharedEndpointRefinedSourceSquare (s : sig.SortType) {Y : Scheme.{u}} (q : Y ⟶ X)
    {i j : (Cᵣ).I₀} (p : Y ⟶ (Cᵣ).X i) (r : Y ⟶ (Cᵣ).X j)
    (hp : p ≫ (Cᵣ).f i = q) (hr : r ≫ (Cᵣ).f j = q) :
    (Scheme.Modules.pullback p).map ((sharedEndpointRefinedSourceCounit E rank d cover D F i).hom.onSort s) ≫
        ((polynomialCarrierDescentData (equationTheory E) rank d Cᵣ Dᵣ s).hom q p r hp hr).hom =
      canonicalModuleTransition Cᵣ ((A).str.carrier s) ((A).carrierRank s).1.quasiCoherent q p r hp hr ≫
        (Scheme.Modules.pullback r).map ((sharedEndpointRefinedSourceCounit E rank d cover D F j).hom.onSort s) := by
  let C : FppfPolynomialDescentData (equationTheory E) rank d Cᵣ :=
    (fppfPolynomialComparison (equationTheory E) rank d Cᵣ).obj A
  let G : C ≅ Dᵣ := sharedEndpointRefinedDatumIso E rank d cover D F
  have component (k : (Cᵣ).I₀) :
      (G.hom.hom k).onSort s = (sharedEndpointRefinedSourceCounit E rank d cover D F k).hom.onSort s :=
    congrArg (fun h : C.obj k ⟶ (Dᵣ).obj k => h.onSort s)
      (sharedEndpointRefinedDatumIso_hom E rank d cover D F k)
  have comparison :
      ((polynomialCarrierDescentData (equationTheory E) rank d Cᵣ C s).hom q p r hp hr).hom =
        canonicalModuleTransition Cᵣ ((A).str.carrier s) ((A).carrierRank s).1.quasiCoherent q p r hp hr :=
    (polynomialCarrierDescentData_hom (equationTheory E) rank d Cᵣ C q p r hp hr s).trans
      (polynomialComparison_hom_onSort (equationTheory E) rank d Cᵣ A q p r hp hr s)
  have square := @polynomialOrdinaryCarrierSquare (equationTheory E) _ _ rank d X Cᵣ C Dᵣ G.hom s
    Y q i j p r hp hr
  rw [component i, component j, comparison] at square
  exact square

end SHIGURE.PolynomialRealizations
