import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverEffective
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverMaps
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsRecovery

/-! # Descent for the total tensor primitives of Setting 10.1 -/

noncomputable section
namespace SHIGURE.TensorCover
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies
universe u v
variable (sig : Signature.{u}) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)

/-- Effective fppf descent with all test schemes and all structure maps. -/
theorem isEquivalence : (comparison sig cover).IsEquivalence := by
  let ff := fullyFaithful sig cover
  exact ⟨ff.faithful, ff.full, ⟨fun D => ⟨global cover D, ⟨effective cover D⟩⟩⟩⟩

/-- The restriction functor to the actual fiber products of Definition 10.2
is an equivalence, with no local freeness hypothesis. -/
theorem pairwise : (CoeffPairs.comparison (models sig) cover.f).IsEquivalence := by
  letI : ((models sig).toDescentData cover.f).IsEquivalence := isEquivalence sig cover
  exact CoeffPairs.comparisonIsEquivalence _ _

/-- For an open covering the same restriction functor gives Zariski descent. -/
theorem zariski (U : Scheme.OpenCover.{v} X) :
    (CoeffPairs.comparison (models sig) U.f).IsEquivalence := by
  let fppf : FppfCover.{u,v} X := U.changeProp (fun i => by
    letI : IsOpenImmersion (U.f i) := U.map_prop i
    exact ⟨inferInstanceAs (Flat (U.f i)),
      inferInstanceAs (LocallyOfFinitePresentation (U.f i))⟩)
  exact pairwise sig fppf

variable {sig} {A B : QuasiCoherentSchemeTensorStructure X sig}
  (m : (CoeffPairs.comparison (models sig) cover.f).obj A ⟶
    (CoeffPairs.comparison (models sig) cover.f).obj B)

/-- Recover a global arrow from any compatible family of tensor maps. -/
def recover : A ⟶ B := by
  letI : ((models sig).toDescentData cover.f).IsEquivalence := isEquivalence sig cover
  exact (CoeffPairs.homEquiv (models sig) cover.f A B).symm m

/-- Its restriction is the given map on every original member. -/
theorem recover_app (i : cover.I₀) :
    (schemeStructurePullbackFunctor (cover.f i)).map (recover cover m) = m.hom.hom i := by
  letI : ((models sig).toDescentData cover.f).IsEquivalence := isEquivalence sig cover
  exact CoeffPairs.preimage_app m i

/-- Local inverses descend uniquely by full faithfulness. -/
theorem recover_isIso (h : ∀ i, IsIso (m.hom.hom i)) :
    IsIso (recover cover m) := by
  letI : ((models sig).toDescentData cover.f).IsEquivalence := isEquivalence sig cover
  exact CoeffPairs.preimage_isIso m h

/-- The resulting inverse restricts to each supplied local inverse. -/
theorem inverse_app (h : ∀ i, IsIso (m.hom.hom i)) (i : cover.I₀) :
    letI := recover_isIso cover m h
    letI := h i
    (schemeStructurePullbackFunctor (cover.f i)).map (inv (recover cover m)) =
      inv (m.hom.hom i) := by
  letI : ((models sig).toDescentData cover.f).IsEquivalence := isEquivalence sig cover
  exact CoeffPairs.inverse_app m h i

end SHIGURE.TensorCover
