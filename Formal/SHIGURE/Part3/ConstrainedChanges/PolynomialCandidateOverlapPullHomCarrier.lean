import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPseudofunctor
import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! # The actual carrier of a pulled overlap model comparison -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

/-- Pulling an overlap arrow further to an actual test reads the original
module map conjugated by the same two composition comparisons. -/
theorem pullHom_carrier
    {V : Theory.{u}} [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rank : V.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds V.signature}
    {X₁ X₂ Y Z : Scheme.{u}}
    (A : SheafPolynomialModel X₁ V rank d) (B : SheafPolynomialModel X₂ V rank d)
    {p : Y ⟶ X₁} {q : Y ⟶ X₂} (m : A.pullback p ⟶ B.pullback q)
    (g : Z ⟶ Y) (gp : Z ⟶ X₁) (gq : Z ⟶ X₂)
    (hp : g ≫ p = gp) (hq : g ≫ q = gq) (s : V.signature.SortType) :
    (pullHom (F := sheafPolynomialModelsPseudofunctor V rank d) m g gp gq hp hq).onSort s =
      ((Scheme.Modules.pullbackComp g p ≪≫ Scheme.Modules.pullbackCongr hp).app
        (A.str.carrier s)).inv ≫ (Scheme.Modules.pullback g).map (m.onSort s) ≫
      ((Scheme.Modules.pullbackComp g q ≪≫ Scheme.Modules.pullbackCongr hq).app
        (B.str.carrier s)).hom := by
  subst gp
  subst gq
  simp only [pullHom]
  change (Scheme.Modules.pullbackComp g p).inv.app (A.str.carrier s) ≫
    (Scheme.Modules.pullback g).map (m.onSort s) ≫
      (Scheme.Modules.pullbackComp g q).hom.app (B.str.carrier s) = _
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.trans_refl, Iso.app_inv, Iso.app_hom]

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointOverlap
