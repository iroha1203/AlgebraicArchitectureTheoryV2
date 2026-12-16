import Formal.SHIGURE.Part4.HomologicalFoundations.LowExtResidual

/-!
# Changing the equations in (12.1), Theorem 12.4

Implementation notes. Keep the polynomial presentation and its ideal fixed.
For each family of equations take the image of evaluation on the conormal
module. Using the entire product would allow tuples violating the relations
among redundant equations. The dual differential in these coordinates gives
the submodule of corrections before passing to the quotient.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open Algebra Conormal SquareZero
universe u
variable {k ι : Type u} [CommRing k] {A : CommAlgCat.{u} k}
  (S : Generators k A ι) (M : ModuleCat.{u} A) {J L : Type*}
  (f : J → S.toExtension.Ring) (hf : Ideal.span (Set.range f) = S.toExtension.ker)
  (g : L → S.toExtension.Ring) (hg : Ideal.span (Set.range g) = S.toExtension.ker)

/-- Evaluate a functional from (12.1) on the classes of the chosen equations. -/
def equationValues : (S.toExtension.Cotangent →ₗ[A] M) →ₗ[A] (J → M) where
  toFun r j := r (Extension.Cotangent.mk (P := S.toExtension)
    ⟨f j, hf.le (Ideal.subset_span (Set.mem_range_self j))⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The spanning hypothesis of Theorem 12.4 already gives uniqueness on
the conormal module, even when the equations have syzygies. -/
theorem equationValues_injective : Function.Injective (equationValues S M f hf) := by
  intro r s h
  exact LinearMap.ext_on_range
    (Extension.Cotangent.span_eq_top_of_span_eq_ker (P := S.toExtension) f hf)
    (fun j => congrFun h j)

/-- Coordinates for the numerator of (12.1) on a generating family. -/
def equationEquiv : (S.toExtension.Cotangent →ₗ[A] M) ≃ₗ[A]
    LinearMap.range (equationValues S M f hf) :=
  LinearEquiv.ofInjective _ (equationValues_injective S M f hf)

/-- The correction in the coordinate of an equation is evaluation on its
actual conormal differential, as in (12.2). -/
theorem equationEquiv_dual (d : S.toExtension.CotangentSpace →ₗ[A] M) (j : J) :
    (equationEquiv S M f hf (dual S.toExtension M d)).val j =
      d (S.toExtension.cotangentComplex (Extension.Cotangent.mk (P := S.toExtension)
        ⟨f j, hf.le (Ideal.subset_span (Set.mem_range_self j))⟩)) := rfl

/-- The quotient of compatible tuples by the coordinate corrections in (12.1). -/
abbrev EquationObstruction :=
  LinearMap.range (equationValues S M f hf) ⧸
    LinearMap.range ((equationEquiv S M f hf).toLinearMap.comp (dual S.toExtension M))

/-- The numerator identification transports the image of the dual differential
onto all coordinate corrections, giving (12.1) in the chosen equations. -/
def equationComparison : Obstruction S.toExtension M ≃ₗ[A] EquationObstruction S M f hf :=
  Submodule.Quotient.equiv _ _ (equationEquiv S M f hf) (LinearMap.range_comp _ _).symm

/-- Compute the comparison of Theorem 12.4 on a representative. -/
theorem equationComparison_obstruction (r : S.toExtension.Cotangent →ₗ[A] M) :
    equationComparison S M f hf (obstruction S.toExtension M r) =
      Submodule.Quotient.mk (equationEquiv S M f hf r) := rfl

/-- Change from one family generating the relation ideal to any other,
including the addition of redundant Laws in Theorem 12.4. -/
def changeEquations : EquationObstruction S M f hf ≃ₗ[A] EquationObstruction S M g hg :=
  (equationComparison S M f hf).symm.trans (equationComparison S M g hg)

/-- The comparison of (12.1) with the full Ext group commutes with
changing equations on every class, as required by Theorem 12.4. -/
theorem toExtOne_changeEquations (z : EquationObstruction S M f hf) :
    Cotangent.toExtOne A M S
      ((equationComparison S M g hg).symm (changeEquations S M f hf g hg z)) =
    Cotangent.toExtOne A M S ((equationComparison S M f hf).symm z) := by
  exact congrArg (Cotangent.toExtOne A M S)
    ((equationComparison S M g hg).symm_apply_apply _)

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra k R] [Algebra k B]
  (x : A →ₐ[k] R) (π : B →ₐ[k] R) (hp : Function.Surjective π)

/-- In the square-zero setting of Theorem 12.2 each component is the
primitive residual of that particular equation in the extension ring. -/
theorem equationEquiv_residual (h : RingHom.ker π ^ 2 = ⊥) :
    letI := x.toAlgebra
    ∀ (a : S.toExtension.Hom (Extension.ofSurjective π hp)) (j : J),
      includeCoeff (E := Extension.ofSurjective π hp) h
        ((equationEquiv S (Cotangent.coefficients A x π hp) f hf
          (Extension.Cotangent.map a)).val j) = a.toAlgHom (f j) := by
  letI := x.toAlgebra
  refine fun a j => ?_
  exact residual_mk (E := Extension.ofSurjective π hp) h a
    ⟨f j, hf.le (Ideal.subset_span (Set.mem_range_self j))⟩

/-- Compute the specified Ext class of (12.1) in the chosen equations
using any ambient lift of the point in Theorem 12.2. -/
theorem equationComparison_specifiedExt :
    letI := x.toAlgebra
    let N := Cotangent.coefficients A x π hp
    ∀ a : S.toExtension.Hom (Extension.ofSurjective π hp),
      equationComparison S N f hf
        ((Cotangent.toExtOne A N S).symm (Cotangent.specifiedExt A x π hp)) =
      Submodule.Quotient.mk (equationEquiv S N f hf (Extension.Cotangent.map a)) := by
  letI := x.toAlgebra
  refine fun a => ?_
  rw [Cotangent.specifiedExt_eq A x π hp S, AddEquiv.symm_apply_apply,
    atPoint_eq S x π hp a]
  exact equationComparison_obstruction _ _ _ _ _

/-- Theorem 12.4. The two lists of primitive residuals give corresponding
classes even when their ambient lifts are chosen independently. -/
theorem changeEquations_residual :
    letI := x.toAlgebra
    let N := Cotangent.coefficients A x π hp
    ∀ a b : S.toExtension.Hom (Extension.ofSurjective π hp),
      changeEquations S N f hf g hg
        (Submodule.Quotient.mk (equationEquiv S N f hf (Extension.Cotangent.map a))) =
      Submodule.Quotient.mk (equationEquiv S N g hg (Extension.Cotangent.map b)) := by
  letI := x.toAlgebra
  refine fun a b => ?_
  rw [← equationComparison_specifiedExt S f hf x π hp a,
    ← equationComparison_specifiedExt S g hg x π hp b]
  exact congrArg (equationComparison S (Cotangent.coefficients A x π hp) g hg)
    ((equationComparison S (Cotangent.coefficients A x π hp) f hf).symm_apply_apply _)

end SHIGURE.FirstOrder
