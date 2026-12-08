import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCarrier
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointCarrierRecovery

/-! # Effective descent at the originally specified polynomial endpoints -/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges RealizationFamilies

variable {X : Scheme.{u}} {S U : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
  {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds U.signature}
  {A : SheafPolynomialModel X S m d} {F : SheafPolynomialModel X U n e}
  {a : Interpretation S U} (cover : FppfCover.{u,v} X)
  (L : ∀ i, SheafPolynomialEndpointIso a (A.pullback (cover.f i)) (F.pullback (cover.f i)))

/-- Existing effective descent reconstructs the complete endpoint between
the prescribed models and recovers every original local endpoint. -/
theorem endpointNativeCover_existsUnique (compatible : EndpointNativeCoverCompatible cover L) :
    ∃! c : SheafPolynomialEndpointIso a A F, ∀ i, c.pullback (cover.f i) = L i := by
  let maps (s : S.signature.SortType) :=
    Classical.choose (endpointNativeCoverCarrier_exists cover L compatible s)
  have readout (i : cover.I₀) (s : S.signature.SortType) :
      (Scheme.Modules.pullback (cover.f i)).mapIso (maps s) = (L i).onSort s :=
    (Classical.choose_spec (endpointNativeCoverCarrier_exists cover L compatible s) i).trans
      (endpointNativeCoverLocalIso_onSort cover L s i)
  exact endpointOfFppfCarriers_existsUnique cover L maps readout

end SHIGURE.PolynomialRealizations
