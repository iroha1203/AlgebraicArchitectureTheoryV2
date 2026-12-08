import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialChangePullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison

/-!
# Effective descent at the originally specified polynomial endpoints

## Implementation notes

State the square using the actual forward carrier maps on every overlap test. The existing
fppf endpoint theorem uses this square and derives the inverse square by cancellation.
Storing the inverse condition would duplicate data already forced by the local isomorphisms.
-/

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

/-- At each source sort, the original sheaf isomorphism satisfies the canonical
module descent square on every test of two cover members. -/
structure EndpointNativeCoverCompatible : Prop where
  /-- The native square of the forward arrow of the local endpoint isomorphisms. -/
  onSort (s : S.signature.SortType) {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j) (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) :
    (Scheme.Modules.pullback p).map ((L i).onSort s).hom ≫
        canonicalModuleTransition cover (F.str.carrier (a.onSort s))
          (F.carrierRank (a.onSort s)).1.quasiCoherent q p r hp hr =
      canonicalModuleTransition cover (A.str.carrier s) (A.carrierRank s).1.quasiCoherent q p r hp hr ≫
        (Scheme.Modules.pullback r).map ((L j).onSort s).hom

/-- A recovered local family satisfies the native square of the same original global
endpoint on every test. -/
theorem endpointNativeCoverCompatible_of_readout (c : SheafPolynomialEndpointIso a A F)
    (readout : ∀ i, c.pullback (cover.f i) = L i) : EndpointNativeCoverCompatible cover L := by
  have compatible : EndpointNativeCoverCompatible cover (fun i => c.pullback (cover.f i)) := by
    refine ⟨fun s {Y} q {i j} p r hp hr => ?_⟩
    let C := fppfModuleComparison cover
    let source := C.obj ⟨A.str.carrier s, (A.carrierRank s).1.quasiCoherent⟩
    let target := C.obj ⟨F.str.carrier (a.onSort s), (F.carrierRank (a.onSort s)).1.quasiCoherent⟩
    let map : source ⟶ target := C.map (ObjectProperty.homMk (c.onSort s).hom)
    exact @moduleDatumMap_comm X cover source target map Y q i j p r hp hr
  exact (funext readout) ▸ compatible

end SHIGURE.PolynomialRealizations
