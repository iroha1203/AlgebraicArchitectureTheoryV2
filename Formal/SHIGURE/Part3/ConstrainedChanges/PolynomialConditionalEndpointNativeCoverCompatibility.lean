import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangeComparisons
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

/-- The local endpoint at one sort, typed in the module categories used
directly by the effective module descent theorem. -/
def endpointNativeCoverLocalIso (s : S.signature.SortType) (i : cover.I₀) :
    (Scheme.Modules.pullback (cover.f i)).obj (A.str.carrier s) ≅
      (Scheme.Modules.pullback (cover.f i)).obj (F.str.carrier (a.onSort s)) :=
  (L i).onSort s

/-- The module-typed local carrier is the original whole endpoint at this sort. -/
theorem endpointNativeCoverLocalIso_onSort (s : S.signature.SortType) (i : cover.I₀) :
    endpointNativeCoverLocalIso cover L s i = (L i).onSort s :=
  rfl

/-- Each actual native module isomorphism obeys the original comparison square. -/
structure EndpointNativeCoverCompatible : Prop where
  /-- The original module square at each actual source sort. -/
  onSort (s : S.signature.SortType) : ModuleIsoCoverCompatible cover (A.str.carrier s) (F.str.carrier (a.onSort s))
    (A.carrierRank s).1.quasiCoherent (F.carrierRank (a.onSort s)).1.quasiCoherent
    (endpointNativeCoverLocalIso cover L s)

end SHIGURE.PolynomialRealizations
