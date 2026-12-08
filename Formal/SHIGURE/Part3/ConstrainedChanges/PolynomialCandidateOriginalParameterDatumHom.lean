import Formal.SHIGURE.Part2.Families.StructuredOperationDescent

/-! # Native module maps as morphisms of fppf descent data -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent

/-- Form the ordinary descent-data morphism of the given native component
maps when their actual module transition squares commute. -/
def fppfModuleDatumHomOfNative {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
    (A B : FppfModuleDescentData cover) (m : ∀ r, (A.obj r).obj ⟶ (B.obj r).obj)
    (comm : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) {r l : cover.I₀}
      (a : Y ⟶ cover.X r) (b : Y ⟶ cover.X l) (ha : a ≫ cover.f r = q) (hb : b ≫ cover.f l = q),
        (Scheme.Modules.pullback a).map (m r) ≫ (B.hom q a b ha hb).hom =
          (A.hom q a b ha hb).hom ≫ (Scheme.Modules.pullback b).map (m l)) :
    A ⟶ B where
  hom r := ObjectProperty.homMk (m r)
  comm := by
    intro Y q r l a b ha hb
    exact ObjectProperty.hom_ext _ (comm q a b ha hb)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
