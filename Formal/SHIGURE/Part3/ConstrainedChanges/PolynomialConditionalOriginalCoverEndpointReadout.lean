import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalNormalizedSharedEndpoint
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointRestrictionAlong

/-! # A reconstructed original endpoint restricts to the same framed charts -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges

/-- The original restriction uses the forward target composition comparison. -/
private theorem restrictEndpointAlong_carrierHom
    {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {S U : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
    [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds U.signature}
    {B : SheafPolynomialModel Y S m d} {F : SheafPolynomialModel X U n e}
    {a : Interpretation S U} (c : SheafPolynomialEndpointIso a B (F.pullback f))
    (s : S.signature.SortType) :
    ((restrictEndpointAlong f g c).onSort s).hom =
      (Scheme.Modules.pullback g).map (c.onSort s).hom ≫ (F.pullbackCompIso f g).hom.onSort (a.onSort s) := by
  change 𝟙 ((B.pullback g).str.carrier s) ≫
      ((Scheme.Modules.pullback g).map (c.onSort s).hom ≫ (F.pullbackCompIso f g).hom.onSort (a.onSort s)) = _
  exact Category.id_comp _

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
local notation "A" => polynomialDescendedModel E rank d cover D

/-- Restrict the actual coarse recovery, or recover from the global model
on the refined chart: both ways use the same whole original endpoint. -/
theorem originalCoverEndpoint_refinement (c : SheafPolynomialEndpointIso a A F) (i : (Cᵣ).I₀) :
    restrictEndpointAlong (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F τ i)
      (originalCoverEndpoint E rank d cover D F a c i.1) =
    SheafPolynomialEndpointIso.conjugateByModelIso
      (sharedEndpointRefinedSourceCounit E rank d cover D F τ i).symm (Iso.refl _)
      (c.pullback ((Cᵣ).f i)) := by
  apply SheafPolynomialEndpointIso.ext
  funext s
  apply Iso.ext
  let g := sharedEndpointFrameMap E rank d cover D F τ i
  let f := cover.f i.1
  let coarse := polynomialDescendedLocalModelIso E rank d cover D i.1
  let refined := sharedEndpointRefinedSourceCounit E rank d cover D F τ i
  let lhs := originalCoverEndpoint E rank d cover D F a c i.1
  let rhs := conjugateFixedEndpointSource refined.symm (c.pullback ((Cᵣ).f i))
  have hl : (lhs.onSort s).hom =
      coarse.inv.onSort s ≫ (Scheme.Modules.pullback f).map (c.onSort s).hom :=
    conjugateFixedEndpointSource_hom coarse.symm (c.pullback f) s
  have hr : (rhs.onSort s).hom =
      refined.inv.onSort s ≫ (Scheme.Modules.pullback ((Cᵣ).f i)).map (c.onSort s).hom :=
    conjugateFixedEndpointSource_hom refined.symm (c.pullback ((Cᵣ).f i)) s
  have source : refined.inv.onSort s =
      (Scheme.Modules.pullback g).map (coarse.inv.onSort s) ≫
        (Scheme.Modules.pullbackComp g f).hom.app ((A).str.carrier s) :=
    sharedEndpointRefinedSourceCounit_inv_onSort E rank d cover D F τ i s
  change ((restrictEndpointAlong f g lhs).onSort s).hom = (rhs.onSort s).hom
  rw [restrictEndpointAlong_carrierHom, hl, hr, source,
    SheafPolynomialModel.pullbackCompIso_hom_onSort, Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg (fun h => (Scheme.Modules.pullback g).map (coarse.inv.onSort s) ≫ h)
    ((Scheme.Modules.pullbackComp g f).hom.naturality (c.onSort s).hom)

/-- The coarse member isomorphisms obtained from the descended endpoint
recover the original refined chart isomorphisms after actual restriction. -/
theorem originalCoverEndpoint_recovers (L : SharedEndpointChartFamily E rank d cover D F a τ)
    (c : SheafPolynomialEndpointIso a A F)
    (readout : ∀ i, c.pullback ((Cᵣ).f i) = normalizedSharedEndpoint E rank d cover D F a τ L i)
    (i : (Cᵣ).I₀) :
    restrictEndpointAlong (cover.f i.1) (sharedEndpointFrameMap E rank d cover D F τ i)
      (originalCoverEndpoint E rank d cover D F a c i.1) = L i := by
  rw [originalCoverEndpoint_refinement E rank d cover D F a τ, readout i]
  exact normalizedSharedEndpoint_recovers E rank d cover D F a τ L i

end SHIGURE.PolynomialRealizations
