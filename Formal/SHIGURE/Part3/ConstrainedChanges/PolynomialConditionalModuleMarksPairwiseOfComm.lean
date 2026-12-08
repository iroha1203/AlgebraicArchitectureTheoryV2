import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarkOverlaps

/-! # Restrict native module squares to the actual overlap legs -/

universe u v

namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent

/-- Restrict the module-mark equation on all overlap tests to the literal double overlap. -/
theorem polynomialModuleMarksPairwise_of_comm
    {X : Scheme.{u}} (cover : FppfCover.{u,v} X) (A B : FppfModuleDescentData cover)
    (mark : ∀ i, (A.obj i).obj ⟶ (B.obj i).obj)
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : cover.I₀}
      (p : Y ⟶ cover.X i) (r : Y ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      (Scheme.Modules.pullback p).map (mark i) ≫ (B.hom q p r hp hr).hom =
        (A.hom q p r hp hr).hom ≫ (Scheme.Modules.pullback r).map (mark j)) :
    PolynomialModuleMarksPairwise cover A B mark :=
  fun i j =>
    let p := pullback.fst (cover.f i) (cover.f j)
    let r := pullback.snd (cover.f i) (cover.f j)
    let q := p ≫ cover.f i
    let hr : r ≫ cover.f j = q := pullback.condition.symm
    @comm _ q i j p r rfl hr

end SHIGURE.PolynomialRealizations
