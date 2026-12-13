import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEndpointNativeCoverCompatibility
import Formal.SHIGURE.Part2.Families.StructuredOperationDescent

/-! # Cancellation on overlaps of compatible endpoint families

The transition on the source carrier is an isomorphism. Cancelling it
transfers equality on one cover member to every overlap with that member.
-/

universe u
noncomputable section

namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

/-- If two compatible native families agree on the first cover member, their
second arrows agree after pullback to the same overlap test. -/
theorem endpointCompatible_cancelSource {X Y : Scheme.{u}} {S U : Theory.{u}}
    [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
    {m : S.signature.SortType → ℕ} {n : U.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.signature} {e : SheafPolynomialDegreeBounds U.signature}
    {A : SheafPolynomialModel X S m d} {B : SheafPolynomialModel X U n e} {a : Interpretation S U}
    (cover : FppfCover X)
    (L K : ∀ i, SheafPolynomialEndpointIso a (A.pullback (cover.f i)) (B.pullback (cover.f i)))
    (l : EndpointNativeCoverCompatible cover L) (k : EndpointNativeCoverCompatible cover K)
    (s : S.signature.SortType) (q : Y ⟶ X) {i j : cover.I₀} (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
    (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q) (same : L i = K i) :
    (Scheme.Modules.pullback r).map ((L j).onSort s).hom =
      (Scheme.Modules.pullback r).map ((K j).onSort s).hom := by
  let M := A.str.carrier s
  let c := moduleCompositionIso (cover.f i) p q hp M
  let d := moduleCompositionIso (cover.f j) r q hr M
  let t := c ≪≫ d.symm
  have transition :
      canonicalModuleTransition cover M (A.carrierRank s).1.quasiCoherent q p r hp hr = t.hom :=
    canonicalModuleTransition_eq_composition cover M (A.carrierRank s).1.quasiCoherent q p r hp hr
  have first := l.onSort s q p r hp hr
  have second := k.onSort s q p r hp hr
  rw [same, transition] at first
  rw [transition] at second
  exact (cancel_epi t.hom).mp (first.symm.trans second)

end SHIGURE.PolynomialRealizations
