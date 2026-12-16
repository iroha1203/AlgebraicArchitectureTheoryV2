import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.LayeredCoverTransport
import Formal.SHIGURE.Part4.DoubleDescent.DomainLawsFamily

/-! # Tensor conditions on the coefficient axis of Theorem 10.6

## Implementation notes

Use the expanded tensor signature on overlaps. The maps on the
auxiliary sorts are part of the tensor morphism. Monicity on each
chart detects the actual domains. This allows the inclusion tests to
use the original domain maps and the tensor equations simultaneously.
-/

noncomputable section
namespace SHIGURE.DomainLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
open CoeffPairs.Nerve
universe u v w
variable {k : Type u} [CommRing k] {sig : Signature.{u}} {I : Type w}
    (P : AffineLawPresentation k (expanded sig)) (L : I → Clause sig)
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (U : FppfCover.{u,v} X)

/-- All three tests on the transition family of expanded tensor data. -/
abbrev nerve := checked (both (DomainCover.localValid sig U) (localLaws P L b U))

/-- The transition equations, domain condition and Laws survive isomorphism. -/
theorem nerve_of_iso {D E : Raw (TensorCover.models (expanded sig)) U.f}
    (e : D ≅ E) : nerve P L b U D → nerve P L b U E :=
  checked_of_iso _ (both_of_iso _ _ (DomainCover.localValid_of_iso U)
    (localLaws_of_iso P L b U)) e

/-- The coefficient comparison for tensor realizations with specified domains. -/
def nerveComparison :
    (laws P L b).FullSubcategory ⥤ (nerve P L b U).FullSubcategory :=
  comparison P L b U ⋙ flatten _ _ ⋙ includePairs _

/-- The same pullbacks of all structure maps, including the auxiliary sorts. -/
theorem nerveComparison_map {A B : (laws P L b).FullSubcategory} (g : A ⟶ B) (i : U.I₀) :
    ((nerveComparison P L b U).map g).hom.app i =
      ((TensorCover.models (expanded sig)).map (U.f i).op.toLoc).toFunctor.map g.hom.hom := rfl

/-- Theorem 10.3 supplies the equivalence with all the tests imposed. -/
theorem nerveEquiv : (nerveComparison P L b U).IsEquivalence := by
  letI := isEquivalence P L b U
  letI := flatten_equiv (DomainCover.localValid sig U) (localLaws P L b U)
  letI := includePairs_equiv (both (DomainCover.localValid sig U) (localLaws P L b U))
  change (comparison P L b U ⋙ flatten _ _ ⋙ includePairs _).IsEquivalence
  infer_instance

/-- Apply the comparison to the original open family. -/
theorem nerveZariski (V : Scheme.OpenCover.{v} X) :
    (nerveComparison P L b (effectiveOpenCoverAsFppf V)).IsEquivalence :=
  nerveEquiv P L b _

end SHIGURE.DomainLaws
