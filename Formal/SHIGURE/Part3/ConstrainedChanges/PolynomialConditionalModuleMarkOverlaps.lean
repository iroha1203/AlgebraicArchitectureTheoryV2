import Formal.SHIGURE.Part2.Schemes.DescentComparisons
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialDescentCarrierComparison

/-!
# A native module map family extends from its geometric overlap squares

## Implementation notes

Check the pairwise equations on the literal geometric intersections of original cover
members. The universal property of the pullback then supplies the equation for every other
overlap test. Quantifying over all tests in the input would restate the native descent
condition instead of exposing the geometric overlap used by matrices.
-/

universe u v

noncomputable section

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (A B : FppfModuleDescentData cover)
  (mark : ∀ i, (A.obj i).obj ⟶ (B.obj i).obj)

/-- Each native map commutes with the actual two transitions on the geometric overlap. -/
def PolynomialModuleMarksPairwise : Prop :=
  ∀ i j : cover.I₀,
    let p := pullback.fst (cover.f i) (cover.f j)
    let v := pullback.snd (cover.f i) (cover.f j)
    let q := p ≫ cover.f i
    let hv : v ≫ cover.f j = q := pullback.condition.symm
    (Scheme.Modules.pullback p).map (mark i) ≫ (B.hom q p v rfl hv).hom =
      (A.hom q p v rfl hv).hom ≫ (Scheme.Modules.pullback v).map (mark j)

/-- All arbitrary test squares follow from the actual geometric overlap squares. -/
theorem polynomialModuleMarks_comm_of_pullbacks
    (compatible : PolynomialModuleMarksPairwise cover A B mark)
    {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
    (p : Y ⟶ cover.X r) (v : Y ⟶ cover.X l)
    (hp : p ≫ cover.f r = q) (hv : v ≫ cover.f l = q) :
    (Scheme.Modules.pullback p).map (mark r) ≫ (B.hom q p v hp hv).hom =
      (A.hom q p v hp hv).hom ≫ (Scheme.Modules.pullback v).map (mark l) := by
  let m (i : cover.I₀) : A.obj i ⟶ B.obj i := ObjectProperty.homMk (mark i)
  let square (i j : cover.I₀) := IsPullback.of_hasPullback (cover.f i) (cover.f j)
  have comm (i j : cover.I₀) :
      let p := pullback.fst (cover.f i) (cover.f j)
      let v := pullback.snd (cover.f i) (cover.f j)
      let q := p ≫ cover.f i
      let hv : v ≫ cover.f j = q := (square i j).w.symm
      (quasiCoherentModulesPseudofunctor.map p.op.toLoc).toFunctor.map (m i) ≫
          B.hom q p v rfl hv =
        A.hom q p v rfl hv ≫
          (quasiCoherentModulesPseudofunctor.map v.op.toLoc).toFunctor.map (m j) := by
    dsimp only
    apply ObjectProperty.hom_ext
    exact compatible i j
  let f : A ⟶ B :=
    { hom := m
      comm := by
        intro Z base i j p₀ p₁ h₀ h₁
        exact descentHom_comm_of_pullbacks square m comm base p₀ p₁ h₀ h₁ }
  exact @moduleDatumMap_comm X cover A B f Y q r l p v hp hv

end SHIGURE.PolynomialRealizations
