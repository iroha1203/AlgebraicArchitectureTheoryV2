import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTestNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ActualEquationBase
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Fppf reflection of actual polynomial equations on every test scheme

## Implementation notes

The values of a nonlinear term are actual module points. Their equality is
reflected by the existing faithful fppf pullback of quasi-coherent module
maps, after cancelling the unit and composition isomorphisms. The independent
test naturality theorem supplies the local term values. No coefficient
presentation, affine test restriction, or Law-reflection witness is input.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X : Scheme.{u}}

/-- The canonical unit and comparison isomorphisms identify equality of point
pullbacks with equality of the original pulled-back module morphisms. Keeping
the test triangle abstract avoids expanding concrete fiber products. -/
private theorem modulePointPullbackOver_eq_iff {T T' : Scheme.{u}}
    {g : T ⟶ X} {g' : T' ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (M : X.Modules) {a b : ModulePoint M g} :
    modulePointPullbackOver t M a = modulePointPullbackOver t M b ↔
      (Scheme.Modules.pullback t.left).map a = (Scheme.Modules.pullback t.left).map b := by
  constructor
  · intro h
    apply (cancel_epi (RealizationFamilies.unitModulePullbackIso t.left).inv).mp
    apply (cancel_mono ((Scheme.Modules.pullbackComp t.left g).hom.app M)).mp
    apply (cancel_mono ((Scheme.Modules.pullbackCongr (Over.w t)).hom.app M)).mp
    simpa only [modulePointPullbackOver, modulePointPullback, Category.assoc] using h
  · intro h
    simp only [modulePointPullbackOver, modulePointPullback, h]

/-- The base-changed cover member is an actual test over an original cover
member, with its specified fiber-product triangle to the original test. -/
def fppfPolynomialTestMap (cover : FppfCover.{u,v} X)
    {T : Scheme.{u}} (g : T ⟶ X) (i : cover.I₀) :
    Over.mk (cover.pullbackHom g i ≫ cover.f i) ⟶ Over.mk g :=
  Over.homMk ((cover.pullback₁ g).f i) (cover.pullbackHom_map g i).symm

/-- Actual module points on any test are determined by the pullbacks along
the base-changed fppf cover, including the full specified test triangles. -/
theorem modulePoint_eq_of_fppfTestPullbacks (cover : FppfCover.{u,v} X)
    {M : X.Modules} (hM : IsQuasiCoherentModule M)
    {T : Scheme.{u}} (g : T ⟶ X) {a b : ModulePoint M g}
    (equal : ∀ i, modulePointPullbackOver (fppfPolynomialTestMap cover g i) M a =
      modulePointPullbackOver (fppfPolynomialTestMap cover g i) M b) : a = b := by
  apply RealizationFamilies.quasiCoherentMap_eq_of_fppf (cover.pullback₁ g)
    (RealizationFamilies.unitModule_isQuasiCoherent T)
    (IsQuasiCoherentModule.pullback (f := g) hM)
  intro i
  exact (modulePointPullbackOver_eq_iff (fppfPolynomialTestMap cover g i) M).mp (equal i)

namespace SheafPolynomialStructure

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- An original unconditional polynomial equation holds on every test if it
holds on every test over each member of an arbitrary fppf cover. -/
theorem equation_holds_of_fppf (A : SheafPolynomialStructure X sig)
    (hA : ∀ s, IsQuasiCoherentModule (A.carrier s)) (cover : FppfCover.{u,v} X)
    (e : ActualPolynomialEquation sig)
    (localLaw : ∀ i (T : Scheme.{u}) (g : T ⟶ cover.X i),
      e.toLaw.Holds (A.toStructure T (g ≫ cover.f i))) :
    ∀ (T : Scheme.{u}) (g : T ⟶ X), e.toLaw.Holds (A.toStructure T g) := by
  intro T g
  apply (Law.holds_equality_totalValue_iff e.left e.right (A.toStructure T g)).2
  intro xs
  apply modulePoint_eq_of_fppfTestPullbacks cover (hA e.result) g
  intro i
  rw [A.term_totalValue_test_naturality_over (fppfPolynomialTestMap cover g i) e.left xs,
    A.term_totalValue_test_naturality_over (fppfPolynomialTestMap cover g i) e.right xs]
  exact (Law.holds_equality_totalValue_iff e.left e.right _).1
    (localLaw i _ (cover.pullbackHom g i)) _

/-- The all-test polynomial equation is equivalent to its genuine local Laws
on all tests over the original members of the fppf cover. -/
theorem equation_holds_iff_fppf (A : SheafPolynomialStructure X sig)
    (hA : ∀ s, IsQuasiCoherentModule (A.carrier s)) (cover : FppfCover.{u,v} X)
    (e : ActualPolynomialEquation sig) :
    (∀ (T : Scheme.{u}) (g : T ⟶ X), e.toLaw.Holds (A.toStructure T g)) ↔
      ∀ i (T : Scheme.{u}) (g : T ⟶ cover.X i),
        e.toLaw.Holds (A.toStructure T (g ≫ cover.f i)) := by
  constructor
  · intro h i T g
    exact h T (g ≫ cover.f i)
  · exact A.equation_holds_of_fppf hA cover e

end SheafPolynomialStructure
end SHIGURE.PolynomialRealizations
