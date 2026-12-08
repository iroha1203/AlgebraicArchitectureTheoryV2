import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointSourceSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointNormalizedReadout

/-! # Transport an original chart square by the actual source counits -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent SemanticChanges RealizationFamilies

private theorem pasteEndpointSquares {C : Type*} [Category C]
    {A₀ A₁ B₀ B₁ F₀ F₁ : C}
    (x : A₀ ⟶ B₀) (y : A₁ ⟶ B₁) (p : A₀ ⟶ A₁) (b : B₀ ⟶ B₁)
    (q : F₀ ⟶ F₁) (h₀ : B₀ ⟶ F₀) (h₁ : B₁ ⟶ F₁)
    (source : x ≫ b = p ≫ y) (endpoint : h₀ ≫ q = b ≫ h₁) :
    (x ≫ h₀) ≫ q = p ≫ (y ≫ h₁) := by
  rw [Category.assoc, endpoint, ← Category.assoc x, source, Category.assoc]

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

/-- A square of the given chart family on the actual test becomes the
canonical square of the source-normalized family on that same test. -/
theorem normalizedSharedEndpoint_square (L : SharedEndpointChartFamily E rank d cover D F a)
    (s : sig.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : (Cᵣ).I₀}
    (p : Y ⟶ (Cᵣ).X i) (r : Y ⟶ (Cᵣ).X j)
    (hp : p ≫ (Cᵣ).f i = q) (hr : r ≫ (Cᵣ).f j = q)
    (endpoint : (Scheme.Modules.pullback p).map ((L i).onSort s).hom ≫
        canonicalModuleTransition Cᵣ (F.str.carrier (a.onSort s))
          (F.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
      ((Dᵣ).hom q p r hp hr).onSort s ≫ (Scheme.Modules.pullback r).map ((L j).onSort s).hom) :
    (Scheme.Modules.pullback p).map ((normalizedSharedEndpoint E rank d cover D F a L i).onSort s).hom ≫
        canonicalModuleTransition Cᵣ (F.str.carrier (a.onSort s))
          (F.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
      canonicalModuleTransition Cᵣ ((A).str.carrier s) ((A).carrierRank s).1.quasiCoherent q p r hp hr ≫
        (Scheme.Modules.pullback r).map ((normalizedSharedEndpoint E rank d cover D F a L j).onSort s).hom := by
  let left := (Scheme.Modules.pullback p).map ((sharedEndpointRefinedSourceCounit E rank d cover D F i).hom.onSort s)
  let right := (Scheme.Modules.pullback r).map ((sharedEndpointRefinedSourceCounit E rank d cover D F j).hom.onSort s)
  let source := canonicalModuleTransition Cᵣ ((A).str.carrier s) ((A).carrierRank s).1.quasiCoherent q p r hp hr
  let target := canonicalModuleTransition Cᵣ (F.str.carrier (a.onSort s))
    (F.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr
  let transition := ((Dᵣ).hom q p r hp hr).onSort s
  have sourceSquare : left ≫ transition = source ≫ right :=
    (congrArg (fun h => left ≫ h)
      (polynomialCarrierDescentData_hom (equationTheory E) rank d Cᵣ Dᵣ q p r hp hr s)).symm.trans
      (sharedEndpointRefinedSourceSquare E rank d cover D F s q (i := i) (j := j) p r hp hr)
  rw [normalizedSharedEndpoint_hom E rank d cover D F a L i s,
    normalizedSharedEndpoint_hom E rank d cover D F a L j s,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  exact pasteEndpointSquares left right source transition target
    ((Scheme.Modules.pullback p).map ((L i).onSort s).hom)
    ((Scheme.Modules.pullback r).map ((L j).onSort s).hom) sourceSquare endpoint

end SHIGURE.PolynomialRealizations
