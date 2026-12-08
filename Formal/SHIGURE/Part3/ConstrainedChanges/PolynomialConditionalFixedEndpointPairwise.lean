import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFixedEndpointMarkInput
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarkOverlaps

/-!
# Check fixed-endpoint compatibility on actual double overlaps

## Implementation notes

Keep the pairwise conditions separately at each original source sort and its interpreted
target sort. This matches the actual rectangular matrix computation. Requiring a global
endpoint map in the input would bypass the descent obligation.
-/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent RealizationFamilies SemanticChanges
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
  {U : Theory.{u}} [IsEmpty U.signature.Rel] [IsEmpty U.signature.Partial]
  {fixedRank : U.signature.SortType → ℕ} {fixedBounds : SheafPolynomialDegreeBounds U.signature}
  (F : SheafPolynomialModel X U fixedRank fixedBounds)
  (a : Interpretation (equationTheory E) U)
  (L : ∀ r, SheafPolynomialEndpointIso a (D.obj r) (F.pullback (cover.f r)))

/-- The endpoint triangle on the actual double overlaps. Its source is the
carrier descent datum of the original model data and its target is the
comparison of the independently specified fixed model. -/
structure PolynomialFixedEndpointPairwiseCompatible : Prop where
  /-- The original geometric triangle at each source sort and interpreted target sort. -/
  onSort (s : sig.SortType) :
    PolynomialModuleMarksPairwise cover
      (polynomialCarrierDescentData (equationTheory E) rank d cover D s)
      ((fppfModuleComparison cover).obj
        ⟨F.str.carrier (a.onSort s), (F.carrierRank (a.onSort s)).1.quasiCoherent⟩)
      (fun i => ((L i).onSort s).hom)

end SHIGURE.PolynomialRealizations
