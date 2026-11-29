import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleFunctorTools

/-! # Coverwise equality of actual structural module arrows -/
noncomputable section
namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
universe u

/-- Equal structural fibers on a common test remain equal after normalizing their target to
the base composite. -/
private theorem atlasPulledFiber_target {P : StackGeometry.SchemePF.{u}}
    {U V : CoGrothendieck P} (a b : U ⟶ V) (hb : a.base = b.base)
    {Y : Scheme.{u}} (q₀ : Y ⟶ U.base) (q₁ : Y ⟶ V.base)
    (ha : q₀ ≫ a.base = q₁) (hc : q₀ ≫ b.base = q₁)
    (h : stackPullFiber a q₀ q₁ ha = stackPullFiber b q₀ q₁ hc) :
    stackPullFiber a q₀ (q₀ ≫ a.base) rfl =
      stackPullFiber b q₀ (q₀ ≫ a.base) (by rw [hb]) := by
  subst q₁
  exact h

/-- Equality of structural module arrows may be checked on explicit common test maps. -/
theorem atlasGrothModuleHom_ext_to
    {U V : CoGrothendieck quasiCoherentModulesPseudofunctor.{u}}
    (cover : FppfCover.{u,u} U.base) (a b : U ⟶ V) (hb : a.base = b.base)
    (q : ∀ i, cover.X i ⟶ V.base)
    (ha : ∀ i, cover.f i ≫ a.base = q i) (hc : ∀ i, cover.f i ≫ b.base = q i)
    (h : ∀ i, stackPullFiber a (cover.f i) (q i) (ha i) =
      stackPullFiber b (cover.f i) (q i) (hc i)) : a = b := by
  apply atlasGrothModuleHom_ext cover a b hb
  intro i
  exact atlasPulledFiber_target a b hb (cover.f i) (q i) (ha i) (hc i) (h i)

end SHIGURE.SchemeDescent
