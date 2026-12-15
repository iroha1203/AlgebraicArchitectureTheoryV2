import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleScalar
import Mathlib.CategoryTheory.Whiskering
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleArrow
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleFunctor

/-! # Degreewise short exactness on the double resolution (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The short exact sequence holds at every bidegree and also along
the edge with the actual ring B as first stage. -/
theorem pair_short_exact (i j : ℕ) :
    Function.Injective ((Tower.inclusion A).app (pair f i (j+1))) ∧
    Function.Exact ((Tower.inclusion A).app (pair f i (j+1)))
      ((Tower.projection A).app (pair f i (j+1))) ∧
    Function.Surjective ((Tower.projection A).app (pair f i (j+1))) := by
  let T := pair f i (j+1)
  letI : Algebra (stage B i) A := (T.aug.comp T.base).toAlgebra
  letI : Algebra (MvPolynomial (stage (target f i) j) (stage B i)) A := T.aug.toAlgebra
  let s : Algebra k (MvPolynomial (stage (target f i) j) (stage B i)) := T.Q.algebra
  let t : Algebra (stage B i) (MvPolynomial (stage (target f i) j) (stage B i)) :=
    T.base.toAlgebra
  letI := s
  letI := t
  letI : IsScalarTower k (stage B i) (MvPolynomial (stage (target f i) j) (stage B i)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower (stage B i) (MvPolynomial (stage (target f i) j) (stage B i)) A :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact polynomial_sequence k (stage B i) A (stage (target f i) j) s t
    (Algebra.algebra_ext _ _ (fun _ => rfl)) (Algebra.algebra_ext _ _ (fun _ => rfl))

/-- The inclusion of differentials from B's resolution into the absolute
differentials on the double resolution, natural in both indices. -/
def firstMap : resolution f ⋙ Tower.lower A ⟶ resolution f ⋙ Tower.absolute A :=
  Functor.whiskerLeft (resolution f) (Tower.inclusion A)

/-- The projection to the relative differentials, natural in both indices. -/
def secondMap : resolution f ⋙ Tower.absolute A ⟶ resolution f ⋙ Tower.relative A :=
  Functor.whiskerLeft (resolution f) (Tower.projection A)

/-- Short exactness of the natural sequence of bisimplicial modules. -/
theorem resolution_short_exact (p : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    Function.Injective ((firstMap f).app p) ∧
    Function.Exact ((firstMap f).app p) ((secondMap f).app p) ∧
    Function.Surjective ((secondMap f).app p) :=
  pair_short_exact f (p.1.unop.len + 1) p.2.unop.len

end SHIGURE.Transitivity
