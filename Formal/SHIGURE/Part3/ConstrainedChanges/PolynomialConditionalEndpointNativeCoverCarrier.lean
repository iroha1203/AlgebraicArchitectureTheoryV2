import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCompatibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleIsoDescent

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

/-- Descend one carrier isomorphism and recover both original local maps at
that sort, with quasi-coherence supplied by the two original rank conditions. -/
theorem endpointNativeCoverCarrier_exists (compatible : EndpointNativeCoverCompatible cover L)
    (s : S.signature.SortType) :
    ∃ c : A.str.carrier s ≅ F.str.carrier (a.onSort s),
      ∀ i, (Scheme.Modules.pullback (cover.f i)).mapIso c = endpointNativeCoverLocalIso cover L s i :=
  exists_moduleIso_of_fppf_compatible cover (A.str.carrier s) (F.str.carrier (a.onSort s))
    (A.carrierRank s).1.quasiCoherent (F.carrierRank (a.onSort s)).1.quasiCoherent
    (endpointNativeCoverLocalIso cover L s) (compatible.onSort s)

end SHIGURE.PolynomialRealizations
