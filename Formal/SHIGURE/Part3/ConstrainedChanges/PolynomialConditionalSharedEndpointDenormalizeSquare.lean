import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointSourceSquare
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSharedEndpointNormalizedReadout

/-! # Recover the original native square from a normalized endpoint square -/

universe u v

noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges RealizationFamilies

/-- Cancellation of the left source counit recovers the given original endpoint square. -/
private theorem unpasteEndpointSquare {C : Type*} [Category C]
    {A₀ A₁ B₀ B₁ F₀ F₁ : C}
    (x : A₀ ≅ B₀) (y : A₁ ⟶ B₁) (p : A₀ ⟶ A₁) (b : B₀ ⟶ B₁)
    (q : F₀ ⟶ F₁) (h₀ : B₀ ⟶ F₀) (h₁ : B₁ ⟶ F₁)
    (source : x.hom ≫ b = p ≫ y) (normalized : (x.hom ≫ h₀) ≫ q = p ≫ (y ≫ h₁)) :
    h₀ ≫ q = b ≫ h₁ := by
  apply (cancel_epi x.hom).1
  calc
    x.hom ≫ (h₀ ≫ q) = (x.hom ≫ h₀) ≫ q := (Category.assoc _ _ _).symm
    _ = p ≫ (y ≫ h₁) := normalized
    _ = (p ≫ y) ≫ h₁ := (Category.assoc _ _ _).symm
    _ = (x.hom ≫ b) ≫ h₁ := congrArg (fun f => f ≫ h₁) source.symm
    _ = x.hom ≫ (b ≫ h₁) := Category.assoc _ _ _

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
local notation "A" => polynomialDescendedModel E rank d cover D
local notation "norm" => normalizedSharedEndpoint E rank d cover D F a

/-- The actual source counit reflects the normalized square to the original
carrier datum on the same test. -/
theorem normalizedSharedEndpoint_reflects_square (L : SharedEndpointChartFamily E rank d cover D F a)
    (s : sig.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : (Cᵣ).I₀}
    (p : Y ⟶ (Cᵣ).X i) (r : Y ⟶ (Cᵣ).X j)
    (hp : p ≫ (Cᵣ).f i = q) (hr : r ≫ (Cᵣ).f j = q)
    (normalized : (Scheme.Modules.pullback p).map (((norm L) i).onSort s).hom ≫
      canonicalModuleTransition Cᵣ (F.str.carrier (a.onSort s))
        (F.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
      canonicalModuleTransition Cᵣ ((A).str.carrier s) ((A).carrierRank s).1.quasiCoherent q p r hp hr ≫
        (Scheme.Modules.pullback r).map (((norm L) j).onSort s).hom) :
    (Scheme.Modules.pullback p).map ((L i).onSort s).hom ≫
      canonicalModuleTransition Cᵣ (F.str.carrier (a.onSort s))
        (F.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
      ((polynomialCarrierDescentData (equationTheory E) rank d Cᵣ Dᵣ s).hom q p r hp hr).hom ≫
        (Scheme.Modules.pullback r).map ((L j).onSort s).hom := by
  let counit (k : (Cᵣ).I₀) :=
    (sheafPolynomialCarrier (X := (Cᵣ).X k) (T := equationTheory E) (n := rank) (d := d) s).mapIso
      (sharedEndpointRefinedSourceCounit E rank d cover D F k)
  rw [normalizedSharedEndpoint_hom E rank d cover D F a L i s,
    normalizedSharedEndpoint_hom E rank d cover D F a L j s,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at normalized
  exact unpasteEndpointSquare ((Scheme.Modules.pullback p).mapIso (counit i))
    ((Scheme.Modules.pullback r).map (counit j).hom) _ _ _ _ _
    (sharedEndpointRefinedSourceSquare E rank d cover D F s q (i := i) (j := j) p r hp hr) normalized

end SHIGURE.PolynomialRealizations
