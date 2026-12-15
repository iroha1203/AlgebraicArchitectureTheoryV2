import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleScalar
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleForms
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleFunctor
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Kaehler.Polynomial

/-! # The basis of relative differentials in the transitivity sequence (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Scalar extension of the usual differential basis for any algebra structure
equal to the standard one. The tower supplies its structure by a ring map. -/
private def basisWith (P A ι : Type u) [CommRing P] [CommRing A]
    [Algebra (MvPolynomial ι P) A] (t : Algebra P (MvPolynomial ι P))
    (ht : t = polyBase P P ι) :
    letI := t
    Module.Basis ι A (Forms P (MvPolynomial ι P) A) := by
  subst t
  exact (mvPolynomialBasis P ι).baseChange A

/-- The change of algebra structure does not affect the basis formula. -/
private theorem basisWith_apply (P A ι : Type u) [CommRing P] [CommRing A]
    [Algebra (MvPolynomial ι P) A] (t : Algebra P (MvPolynomial ι P))
    (ht : t = polyBase P P ι)
    (x : ι) :
    letI := t
    basisWith P A ι t ht x = (1 : A) ⊗ₜ[MvPolynomial ι P] D P (MvPolynomial ι P) (.X x) := by
  subst t
  simp only [basisWith, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]

/-- At horizontal stage i (including the augmentation) and vertical
degree j, the variables index a basis of the actual relative forms. -/
def relativeBasis (i j : ℕ) : Module.Basis (stage (target f i) j) A
    ((Tower.relative A).obj (pair f i (j+1))) := by
  letI : Algebra (MvPolynomial (stage (target f i) j) (stage B i)) A :=
    (pair f i (j+1)).aug.toAlgebra
  exact basisWith (stage B i) A (stage (target f i) j) (pair f i (j+1)).base.toAlgebra
    (Algebra.algebra_ext _ _ (fun _ => rfl))

/-- A label contributes exactly the differential of its variable. -/
theorem relativeBasis_apply (i j : ℕ) (x : stage (target f i) j) :
    let T := pair f i (j+1)
    letI := T.base.toAlgebra
    letI := T.aug.toAlgebra
    relativeBasis f i j x = (1 : A) ⊗ₜ[T.Q] D T.P T.Q (name (target f i) j x) := by
  letI : Algebra (MvPolynomial (stage (target f i) j) (stage B i)) A :=
    (pair f i (j+1)).aug.toAlgebra
  exact basisWith_apply (stage B i) A (stage (target f i) j) (pair f i (j+1)).base.toAlgebra
    (Algebra.algebra_ext _ _ (fun _ => rfl)) x

/-- Horizontal maps between modules of relative forms, including the
augmentation to the resolution over B. -/
def onRelative {i l : ℕ} (u : Fin l →o Fin i) (j : ℕ) :
    (Tower.relative A).obj (pair f i (j+1)) ⟶ (Tower.relative A).obj (pair f l (j+1)) :=
  (Tower.relative A).map (pairMap f u (OrderHom.id : Fin (j+1) →o _))

/-- Application to a variable uses exactly the change of labels, even at
the augmentation. -/
theorem onRelative_basis {i l : ℕ} (u : Fin l →o Fin i) (j : ℕ) (x : stage (target f i) j) :
    onRelative f u j (relativeBasis f i j x) = relativeBasis f l j (horizontal f u j x) := by
  rw [relativeBasis_apply, relativeBasis_apply]
  dsimp only [onRelative, Tower.relative, ModuleCat.ofHom_apply]
  have e : (pairMap f u (OrderHom.id : Fin (j+1) →o _)).right.toRingHom
      (name (target f i) j x) = name (target f l) j (horizontal f u j x) := by
    change pull (target f l) (OrderHom.id : Fin (j+1) →o _)
      (horizontal f u (j+1) (name (target f i) j x)) = _
    rw [pull_id, AlgHom.id_apply]
    exact vary_name _ _ _ _ j x
  erw [ModuleCat.ofHom_apply, onForms_tmul, e]

end SHIGURE.Transitivity
