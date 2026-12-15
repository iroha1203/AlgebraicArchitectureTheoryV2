import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyLower
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentStage
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Extending the coefficients of the lower differentials in C.1 -/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory AlgebraicTopology PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- The A-action on coefficients of P comes from P → B → A. -/
theorem lower_tower (n : ℕ) :
    letI := f.toAlgebra
    letI : Algebra (stage B (n+1)) B := (pull B (empty (n+1))).toAlgebra
    let T := pair f (n+1) 1
    letI : Algebra (stage B (n+1)) A := (T.aug.comp T.base).toAlgebra
    IsScalarTower (stage B (n+1)) B A := by
  dsimp only
  letI := f.toAlgebra
  letI : Algebra (stage B (n+1)) B := (pull B (empty (n+1))).toAlgebra
  let T := pair f (n+1) 1
  letI : Algebra (stage B (n+1)) A := (T.aug.comp T.base).toAlgebra
  exact IsScalarTower.of_algebraMap_eq (R := stage B (n+1)) (S := B) (A := A)
    (pair_aug f (n+1) 1)

/-- Degreewise cancellation of the two consecutive extensions of scalars. -/
def lowerIso (n : ℕ) :
    (Tower.lower A).obj (pair f (n+1) 1) ≅
      (ModuleCat.extendScalars f.toRingHom).obj
        (ModuleCat.of B (Cotangent.presentation B n).CotangentSpace) := by
  letI := f.toAlgebra
  letI : Algebra (stage B (n+1)) B := (pull B (empty (n+1))).toAlgebra
  let T := pair f (n+1) 1
  letI : Algebra (stage B (n+1)) A := (T.aug.comp T.base).toAlgebra
  letI := lower_tower f n
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange (stage B (n+1)) B A A
    Ω[stage B (n+1)⁄k]).symm.toModuleIso

/-- The comparison inserts the unit of B and retains the same exact differential. -/
theorem lowerIso_tmul (n : ℕ) (a : A) (y : stage B (n+1)) :
    letI := f.toAlgebra
    letI : Algebra (stage B (n+1)) B := (pull B (empty (n+1))).toAlgebra
    let T := pair f (n+1) 1
    letI : Algebra (stage B (n+1)) A := (T.aug.comp T.base).toAlgebra
    let w := D k (stage B (n+1)) y
    let x := a ⊗ₜ[stage B (n+1)] w
    let z := (1 : B) ⊗ₜ[stage B (n+1)] w
    let t := a ⊗ₜ[B] z
    (lowerIso f n).hom x = t := by
  rfl

/-- Pullback of differentials followed by a double scalar extension agrees
with the scalar extension of the pullback over B. -/
theorem lowerIso_natural {n m : ℕ} (g : Fin (m+1) →o Fin (n+1)) :
    (Tower.lower A).map (pairMap f g (OrderHom.id : Fin 1 →o _)) ≫ (lowerIso f m).hom =
      (lowerIso f n).hom ≫ (ModuleCat.extendScalars f.toRingHom).map
        (ModuleCat.ofHom (Algebra.Extension.CotangentSpace.map (Cotangent.operator B g))) := by
  let T := pair f (n+1) 1
  let U := pair f (m+1) 1
  letI := (T.aug.comp T.base).toAlgebra
  letI := (U.aug.comp U.base).toAlgebra
  apply ModuleCat.hom_ext
  apply forms_ext (k := k) (P := T.P) A
  intro a y
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  dsimp only [Tower.lower, ModuleCat.hom_ofHom]
  rw [onForms_tmul]
  erw [lowerIso_tmul, lowerIso_tmul, ModuleCat.ExtendScalars.map_tmul]
  erw [ModuleCat.ofHom_apply, Algebra.Extension.CotangentSpace.map_tmul]
  rfl

end SHIGURE.Transitivity
