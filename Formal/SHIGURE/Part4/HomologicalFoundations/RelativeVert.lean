import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleForms
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentStage

/-!
# Reading the augmented vertical column as standard differentials (C.1)

The tower uses the algebra structure induced by its lower arrow while
the polynomial resolution has its own coefficient algebra structure.
Both have the same structure map. Transport along their equality preserves
each exact differential, with its tensor coefficient.
-/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

section
variable {P C : Type u} [CommRing P] [CommRing C] [Algebra P C]

/-- Change the base algebra instance on a module of forms. -/
def adjust (s t : Algebra k P) (h : s = t) :
    (letI := s; ModuleCat.of C (Forms k P C)) ≅
    (letI := t; ModuleCat.of C (Forms k P C)) := by
  subst t
  exact Iso.refl _

/-- Transport along algebra equality fixes every pure exact tensor. -/
theorem adjust_apply (s t : Algebra k P) (h : s = t) (a : C) (x : P) :
    (adjust (C := C) s t h).hom (letI := s; a ⊗ₜ[P] D k P x) =
      (letI := t; a ⊗ₜ[P] D k P x) := by
  subst t
  rfl

end

/-- A comparison of the relative forms at horizontal stage zero with
the corresponding terms of the normalized resolution before normalization. -/
def relativeColumn (j : ℕ) : (Tower.relative A).obj (pair f 0 (j+1)) ≅
    ModuleCat.of (target f 0) (Cotangent.presentation (target f 0) j).CotangentSpace := by
  letI : Algebra (stage (target f 0) (j+1)) A := (pair f 0 (j+1)).aug.toAlgebra
  exact adjust (C := A) (k := B) (P := stage (target f 0) (j+1))
    (pair f 0 (j+1)).base.toAlgebra (stage (target f 0) (j+1)).algebra
    (Algebra.algebra_ext _ _ (fun _ => rfl))

/-- Computation of the comparison on exact differentials. -/
theorem relativeColumn_apply (j : ℕ) (a : A) (x : stage (target f 0) (j+1)) :
    let T := pair f 0 (j+1)
    letI := T.base.toAlgebra
    letI := T.aug.toAlgebra
    let P := Cotangent.presentation (target f 0) j
    (relativeColumn f j).hom.hom (a ⊗ₜ[T.Q] D T.P T.Q x) =
      (show P.CotangentSpace from (a : target f 0) ⊗ₜ[P.Ring] D (stage B 0) P.Ring x) := by
  letI : Algebra (stage (target f 0) (j+1)) A := (pair f 0 (j+1)).aug.toAlgebra
  exact adjust_apply (k := B) (P := stage (target f 0) (j+1))
    (pair f 0 (j+1)).base.toAlgebra (stage (target f 0) (j+1)).algebra
    (Algebra.algebra_ext _ _ (fun _ => rfl)) a x

/-- Naturality on the augmented vertical column follows from the exact
tensor formulas on both sides. -/
theorem relativeColumn_natural {j m : ℕ} (v : Fin (m+1) →o Fin (j+1)) :
    (Tower.relative A).map (pairMap f (OrderHom.id : Fin 0 →o _) v) ≫
      (relativeColumn f m).hom =
    (relativeColumn f j).hom ≫ ModuleCat.ofHom
      (Algebra.Extension.CotangentSpace.map (Cotangent.operator (target f 0) v)) := by
  let T := pair f 0 (j+1)
  let U := pair f 0 (m+1)
  letI := T.base.toAlgebra
  letI := U.base.toAlgebra
  letI := T.aug.toAlgebra
  letI := U.aug.toAlgebra
  apply ModuleCat.hom_ext
  letI : Module A (ModuleCat.of (target f 0) (Cotangent.presentation (target f 0) m).CotangentSpace) :=
    inferInstanceAs (Module (target f 0) (Cotangent.presentation (target f 0) m).CotangentSpace)
  letI : Algebra (stage (target f 0) (j+1)) A := T.aug.toAlgebra
  letI : Algebra (stage (target f 0) (m+1)) A := U.aug.toAlgebra
  apply forms_ext (k := T.P) (P := T.Q) A
  intro a x
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
  have e : (pairMap f (OrderHom.id : Fin 0 →o _) v).right.toRingHom x =
      pull (target f 0) v x := by
    change pull (target f 0) v (horizontal f (OrderHom.id : Fin 0 →o _) (j+1) x) = _
    rw [horizontal_id, RingHom.id_apply]
  dsimp only [Tower.relative, ModuleCat.hom_ofHom]
  erw [onForms_tmul, e]
  erw [relativeColumn_apply f m, relativeColumn_apply f j]
  erw [Algebra.Extension.CotangentSpace.map_tmul]
  rfl

end SHIGURE.Transitivity
