import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalModuleMarkOverlaps

/-! # Actual overlap diagrams of the same two module descent data -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations

variable {X : Scheme.{u}} (R : FppfCover.{u,u} X)
    (A B : FppfModuleDescentData R) (maps : ∀ r : R.I₀, (A.obj r).obj ⟶ (B.obj r).obj)

/-- The two cover-induced module maps commute with the canonical carrier comparisons on this actual test. -/
abbrev ModuleTestSquare {Y : Scheme.{u}} (q : Y ⟶ X) {r l : R.I₀}
    (p : Y ⟶ R.X r) (t : Y ⟶ R.X l) (hp : p ≫ R.f r = q) (ht : t ≫ R.f l = q) :=
  (Scheme.Modules.pullback p).map (maps r) ≫ (B.hom q p t hp ht).hom =
    (A.hom q p t hp ht).hom ≫ (Scheme.Modules.pullback t).map (maps l)

/-- Apply the all-test Proposition 7.9 square to two maps from the overlap with equal composites to
the base. -/
private theorem pair {r l : R.I₀}
    (p : pullback (R.f r) (R.f l) ⟶ R.X r)
    (t : pullback (R.f r) (R.f l) ⟶ R.X l)
    (he : t ≫ R.f l = p ≫ R.f r)
    (h : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : R.I₀}
      (f : Y ⟶ R.X i) (g : Y ⟶ R.X j) (hf : f ≫ R.f i = q) (hg : g ≫ R.f j = q),
        ModuleTestSquare R A B maps q f g hf hg) :
    ModuleTestSquare R A B maps (p ≫ R.f r) p t rfl he :=
  @h _ (p ≫ R.f r) r l p t rfl he

/-- The native all-test equation specializes to the literal geometric
overlaps of the same original cover data. -/
theorem moduleTests_pairwise
    (h : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {i j : R.I₀}
      (f : Y ⟶ R.X i) (g : Y ⟶ R.X j) (hf : f ≫ R.f i = q) (hg : g ≫ R.f j = q),
        ModuleTestSquare R A B maps q f g hf hg) :
    PolynomialModuleMarksPairwise R A B maps :=
  fun r l => pair R A B maps (r := r) (l := l)
    (pullback.fst (R.f r) (R.f l)) (pullback.snd (R.f r) (R.f l)) pullback.condition.symm h

end SHIGURE.ConstrainedChanges.PolynomialCandidateRefinedEndpointGL
