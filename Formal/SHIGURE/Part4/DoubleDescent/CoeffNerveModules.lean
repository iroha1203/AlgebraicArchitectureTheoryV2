import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveComparison
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsModules

/-! # Actual coefficient comparisons on quasi-coherent modules of Theorem 10.3 -/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory SchemeDescent
universe t u
variable {X : Scheme.{u}}

/-- All module maps on every fppf chart, with the unit tested only on the diagonal. -/
theorem fppf (D : FppfCover.{u,t} X) :
    (compare quasiCoherentModulesPseudofunctor D.f).IsEquivalence := by
  letI := fppfModules_isEquivalence D
  exact compare_isEquivalence _ _

/-- The corresponding equivalence on every Zariski cover. -/
theorem zariski (D : Scheme.OpenCover.{t} X) :
    (compare quasiCoherentModulesPseudofunctor D.f).IsEquivalence := by
  letI := zariskiModules_isEquivalence D
  exact compare_isEquivalence _ _

end SHIGURE.CoeffPairs.Nerve
