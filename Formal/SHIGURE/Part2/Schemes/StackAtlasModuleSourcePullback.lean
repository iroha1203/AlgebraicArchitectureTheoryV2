import Formal.SHIGURE.Part2.Schemes.StackAtlasModulePullbackComponents

/-! # Primitive components of the actual source pullback comparison -/

noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

namespace StackAtlasLocalLifts
variable {F : StackGeometry.SchemePF.{u}} {X : Scheme.{u}}
  {x : F.obj (.mk (op X))} {T : CoGrothendieck F}

/-- The actual global-source comparison has its original three chart
components. This proof does not unfold the generated descent objects. -/
theorem descendedPullbackComparison_hom (s : StackAtlasLocalLifts F x T)
    (A : StackAtlasModuleAction F x) {Y : Scheme.{u}} (f : Y ⟶ T.base) (i : s.cover.I₀) :
    AtlasPullbackComponentFormula quasiCoherentModulesPseudofunctor (s.cover.pullbackHom_map f)
      (s.descendedModuleComparison A) (s.moduleDescentPullbackIso A f) (s.descendedPullbackComparison A f) i :=
  atlasFppfPullbackComparison_component s.cover f (s.descendedModule A)
    (s.descendedModuleComparison A) (s.moduleDescentPullbackIso A f) i

end StackAtlasLocalLifts
end SHIGURE.SchemeDescent
