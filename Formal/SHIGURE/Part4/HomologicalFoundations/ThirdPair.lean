import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdExact
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdSection

/-! # Absolute differentials of the original double stages (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Third
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open AlgebraicTopology

/-- The chain complex used in each column of the additional resolution. -/
def chain (A : CommAlgCat.{u} k) : Tower A ⥤ ChainComplex (ModuleCat.{u} A) ℕ :=
  forms A ⋙ alternatingFaceMapComplex (ModuleCat.{u} A)

variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i j : ℕ)

/-- Evaluation is onto at every bidegree, after taking absolute forms
and extending coefficients to A. -/
theorem pair_onto :
    Function.Surjective (augmentation (pair f (i+1) (j+1))).hom :=
  onto _ (pairSection f i j) (pairSection_spec f i j) (Tower.absolute A)

/-- In degree zero of the additional resolution, the kernel of evaluation
is exactly the image of the difference of the first two faces. -/
theorem pair_zero :
    Function.Exact (((chain A).obj (pair f (i+1) (j+1))).d 1 0).hom
      (augmentation (pair f (i+1) (j+1))).hom :=
  zero_exact _ (pairSection f i j) (pairSection_spec f i j) (Tower.absolute A)

/-- Vanishing in every positive degree of the additional resolution,
with no condition on the k-algebras in the composite. -/
theorem pair_succ (n : ℕ) :
    Function.Exact (((chain A).obj (pair f (i+1) (j+1))).d (n+2) (n+1)).hom
      (((chain A).obj (pair f (i+1) (j+1))).d (n+1) n).hom := by
  unfold chain
  simp only [Functor.comp_obj, alternatingFaceMapComplex_obj_d]
  exact succ_exact _ (pairSection f i j) (pairSection_spec f i j) (Tower.absolute A) n

end SHIGURE.Transitivity.Third
