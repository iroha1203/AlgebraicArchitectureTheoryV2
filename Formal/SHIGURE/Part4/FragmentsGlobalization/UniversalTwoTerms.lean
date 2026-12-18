import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-! # Isomorphisms of complexes in degrees minus one and zero

Assembly lemma for Proposition 13.7(4). The vanishing supplied
by the two-term presentation and the cone on the absolute terms of
Appendix C.1 leaves one square to check in the abelian category.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open CategoryTheory CategoryTheory.Limits
namespace TwoTerms
variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : CochainComplex C ℤ}
  (x : X.X (-1) ≅ Y.X (-1)) (y : X.X 0 ≅ Y.X 0)
  (hx : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (X.X i))
  (hy : ∀ i, i ≠ -1 → i ≠ 0 → IsZero (Y.X i))

/-- Specify both nontrivial components and use the unique maps elsewhere. -/
def atDegree (i : ℤ) : X.X i ≅ Y.X i :=
  if h : i = -1 then h ▸ x
  else if k : i = 0 then k ▸ y
  else (hx i h k).iso (hy i h k)

/-- A commuting square with these components suffices. -/
def iso (w : x.hom ≫ Y.d (-1) 0 = X.d (-1) 0 ≫ y.hom) : X ≅ Y := by
  refine HomologicalComplex.Hom.isoOfComponents (atDegree x y hx hy) ?_
  intro i j hij
  change i + 1 = j at hij
  by_cases h : i = -1
  · subst i
    subst j
    exact w
  by_cases k : i = 0
  · exact (hy j (by omega) (by omega)).eq_of_tgt _ _
  exact (hx i h k).eq_of_src _ _

end TwoTerms

end SHIGURE.Universal
