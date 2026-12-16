import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsRank
import Formal.SHIGURE.Part4.DoubleDescent.TensorLawsEquivalence

/-!
# Adding finite locally free carriers to tensor realization descent

## Implementation notes

The optional number at each sort records a prescribed rank when present.
Its absence permits a varying rank, still with finite local freeness.
The general quasi-coherent statement remains available separately.
-/

noncomputable section
namespace SHIGURE.TensorLaws
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u v
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
  (P : AffineLawPresentation k sig) (n : sig.SortType → Option ℕ)
  {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (U : FppfCover.{u,v} X)

/-- Keep all the Laws and require finite locally free carriers, specifying
a rank only at the selected sorts. -/
def bundles : ObjectProperty (QuasiCoherentSchemeTensorStructure X sig) :=
  fun A => laws P b A ∧ ∀ s, IsFiniteLocallyFreeModule (A.obj.carrier s) ∧
    ∀ r, n s = some r → IsFiniteLocallyFreeOfRank (A.obj.carrier s) r

/-- The same conditions on the original pieces of Definition 10.2. -/
def localBundles : ObjectProperty (CoeffPairs.Data (TensorCover.models sig) U.f) :=
  fun D => ∀ i, bundles P n (U.f i ≫ b) (D.obj i)

/-- The comparison detects the conjunction of Laws and carrier conditions. -/
theorem bundles_iff (A : QuasiCoherentSchemeTensorStructure X sig) :
    bundles P n b A ↔ localBundles P n b U
      ((CoeffPairs.comparison (TensorCover.models sig) U.f).obj A) := by
  constructor
  · intro h i
    exact ⟨(laws_iff P b U A).mp h.1 i, fun s =>
      ⟨(finiteLocallyFree_iff U A s).mp (h.2 s).1 i, fun r hr =>
        (rank_iff U A s r).mp ((h.2 s).2 r hr) i⟩⟩
  · intro h
    exact ⟨(laws_iff P b U A).mpr (fun i => (h i).1), fun s =>
      ⟨(finiteLocallyFree_iff U A s).mpr (fun i => ((h i).2 s).1), fun r hr =>
        (rank_iff U A s r).mpr (fun i => ((h i).2 s).2 r hr)⟩⟩

/-- Every compatible family of arrows remains a morphism after imposing
the chosen carrier restrictions. -/
def bundleComparison :
    (bundles P n b).FullSubcategory ⥤ (localBundles P n b U).FullSubcategory :=
  restrict (CoeffPairs.comparison (TensorCover.models sig) U.f) _ _ (bundles_iff P n b U)

/-- Theorem 10.3 with Lemma B.5 for the selected ranks. -/
theorem bundleComparison_isEquivalence : (bundleComparison P n b U).IsEquivalence := by
  letI := TensorCover.pairwise sig U
  apply restrict_isEquivalence (CoeffPairs.comparison (TensorCover.models sig) U.f)
    (bundles P n b) (localBundles P n b U) (bundles_iff P n b U)
  intro D E e h i
  let ei : D.obj i ≅ E.obj i :=
    (descentEvaluation (TensorCover.models sig) U.f i).mapIso
      ((CoeffPairs.extend _ _).mapIso e)
  exact ⟨localLaws_of_iso P b U e (fun j => (h j).1) i, fun s =>
    ⟨((h i).2 s).1.ofIso (carrierIsoOfIso ei s), fun r hr =>
      (((h i).2 s).2 r hr).ofIso (carrierIsoOfIso ei s)⟩⟩

/-- In particular the same functor is an equivalence on every open cover. -/
theorem bundleZariski (opens : Scheme.OpenCover.{v} X) :
    (bundleComparison P n b (effectiveOpenCoverAsFppf opens)).IsEquivalence :=
  bundleComparison_isEquivalence P n b _

end SHIGURE.TensorLaws
