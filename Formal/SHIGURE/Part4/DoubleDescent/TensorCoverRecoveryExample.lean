import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverExample

/-! # Recovery of a nonunit tensor endomorphism in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.TensorCover.Example
open AlgebraicGeometry CategoryTheory SchemeDescent SchemeDescent.EffectiveExamples
universe v

/-- Recover the chartwise zero endomorphism from its restrictions to
any further fppf covering, with the original specified element. -/
theorem recover_collapse (i : Bool) (U : FppfCover.{0,v} (rationalAffineCover.cover.X i)) :
    recover U ((CoeffPairs.comparison (models sig) U.f).map (collapse i)) = collapse i := by
  letI : ((models sig).toDescentData U.f).IsEquivalence := isEquivalence sig U
  exact (CoeffPairs.homEquiv (models sig) U.f (chart i) (chart i)).symm_apply_apply (collapse i)

/-- On some chart the recovered arrow is genuinely noninvertible,
independently of the choice of the further coverings. -/
theorem recovered_nonunit (U : ∀ i, FppfCover.{0,v} (rationalAffineCover.cover.X i)) :
    ¬ ∀ i, IsIso (recover (U i)
      ((CoeffPairs.comparison (models sig) (U i).f).map (collapse i))) := by
  intro h
  apply contrast.2
  intro i
  rw [← recover_collapse i (U i)]
  exact h i

end SHIGURE.TensorCover.Example
