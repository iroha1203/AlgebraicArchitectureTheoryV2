import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-! # Transporting the three arrows in the comparison of C.1 -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory Pretriangulated
universe u v
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
  (T : Triangle C) {L M N : C}
  (l : T.obj₁ ≅ L) (m : T.obj₂ ≅ M) (r : T.obj₃ ≅ N)

/-- Transport the arrows along the three vertex comparisons. The
codomain of the connecting morphism uses the shifted left comparison. -/
def transport : Triangle C :=
  Triangle.mk (l.inv ≫ T.mor₁ ≫ m.hom) (m.inv ≫ T.mor₂ ≫ r.hom)
    (r.inv ≫ T.mor₃ ≫ l.hom⟦(1 : ℤ)⟧')

/-- The three comparison isomorphisms intertwine all three arrows. -/
def transportIso : T ≅ transport T l m r := by
  refine Triangle.isoMk _ _ l m r ?_ ?_ ?_ <;> simp [transport]

end SHIGURE.Transitivity
