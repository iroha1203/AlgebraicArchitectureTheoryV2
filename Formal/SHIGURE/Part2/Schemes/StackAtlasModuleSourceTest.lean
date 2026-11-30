import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleSourcePullback
import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleNativeReadout

/-! # Further-test readings of the original source pullback datum -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The actual pulled datum retains the original source counit and
composition constraint on every further test. -/
theorem descendedPullbackComparison_test (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y Z : Scheme.{u}} (f : Y ⟶ T.base)
    (q : Z ⟶ Y) (i : s.cover.I₀) (a : Z ⟶ (s.cover.pullback₁ f).X i)
    (ha : a ≫ (s.cover.pullback₁ f).f i = q) :
    AtlasPullbackTestFormula quasiCoherentModulesPseudofunctor (s.cover.pullbackHom_map f)
      (s.descendedModuleComparison A) (s.descendedPullbackComparison A f)
      (s.moduleDescentPullbackIso A f) q i a ha :=
  atlasModuleDescentTestIso_componentBaseChange (s.cover.pullbackHom_map f)
    (s.descendedModuleComparison A) (s.descendedPullbackComparison A f)
    (s.moduleDescentPullbackIso A f) (s.descendedPullbackComparison_hom A f) q i a ha

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
