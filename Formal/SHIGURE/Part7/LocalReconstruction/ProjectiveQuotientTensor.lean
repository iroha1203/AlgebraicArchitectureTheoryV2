import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientAmbient

/-! # Coefficient change on retained ambient tensors and linear comparisons

## Implementation notes

We check the scalar-extension formula for the ambient substitution on all
tensor inputs, whether or not they satisfy the equations. Under the actual
tensor cancellation equivalence this formula is restriction of the original
graph to test algebras over the new ring. Linear comparison graphs transport
by the original module base-change map.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation

open CategoryTheory SymmetricAlgebra
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {T : Type u} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

namespace Presentation

variable (P : Presentation R)

/-- Insert the intermediate coefficient ring in the original tensor test. -/
def expand (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    T ⊗[R] P.ambient ≃ₗ[T] T ⊗[S] (P.change S).ambient :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P.ambient).symm

/-- The intermediate coefficient of a pure tensor is one. -/
theorem expand_tmul (t : T) (m : P.ambient) :
    P.expand S T (t ⊗ₜ[R] m) = t ⊗ₜ[S] ((1 : S) ⊗ₜ[R] m) := rfl

/-- The canonical comparison of duals evaluates identically on the two tensor models. -/
theorem pair_expand (x : T ⊗[R] P.ambient) (l : Module.Dual R P.ambient) :
    (P.change S).pair T (P.expand S T x) (P.extendForm S l) = P.pair T x l := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul t m =>
    rw [P.expand_tmul S]
    have e := (P.change S).pair_tmul t (1 ⊗ₜ[R] m) (P.extendForm S l)
    have v := congrArg (fun a : S => t * algebraMap S T a) (P.extendForm_tmul S l 1 m)
    exact e.trans (v.trans (by
      dsimp only
      rw [mul_one, ← IsScalarTower.algebraMap_apply R S T, P.pair_tmul t m l]))

/-- All ambient polynomials have the same values after the tensor comparison. -/
theorem evaluation_expand (x : T ⊗[R] P.ambient) (p : Sym R P.ambient) :
    (P.change S).evaluation T (P.expand S T x) (P.extendSym S p) = P.evaluation T x p := by
  have e :
      (((P.change S).evaluation T (P.expand S T x)).restrictScalars R).comp (P.extendSym S) =
        P.evaluation T x := by
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro l
    change (P.change S).evaluation T (P.expand S T x) (P.extendSym S (ι R _ l)) =
      P.evaluation T x (ι R _ l)
    rw [extendSym_ι, evaluation_ι]
    exact ((P.change S).evaluation_ι _ _).trans (pair_expand S P x l)
  exact DFunLike.congr_fun e p

/-- The original and changed equations cut out the same actual tensors. -/
theorem holds_expand (x : T ⊗[R] P.ambient) :
    (P.change S).Holds ((P.change S).pair T (P.expand S T x)) ↔ P.Holds (P.pair T x) := by
  rw [holds_iff, holds_iff]
  change P.ideal.map (P.extendSym S).toRingHom ≤
    RingHom.ker ((P.change S).evaluation T (P.expand S T x)) ↔
      P.ideal ≤ RingHom.ker (P.evaluation T x)
  rw [Ideal.map_le_iff_le_comap]
  exact ⟨fun h p hp => (P.evaluation_expand S x p).symm.trans (h hp),
    fun h p hp => (P.evaluation_expand S x p).trans (h hp)⟩

/-- All solutions in either tensor model are obtained from the other. -/
def expandSolutions (T : Type u) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] :
    P.Solution T ≃ (P.change S).Solution T :=
  Equiv.subtypeEquiv (P.expand S T).toEquiv (fun x => (P.holds_expand S x).symm)

/-- Extend a linear comparison on the original modules. -/
def extendLinear {Q : Presentation R} (k : P.ambient ⟶ Q.ambient) :
    (P.change S).ambient ⟶ (Q.change S).ambient :=
  ModuleCat.ofHom (k.hom.baseChange S)

/-- Successive extensions of linear comparisons act by actual tensor cancellation. -/
theorem extendLinear_expand {Q : Presentation R} (k : P.ambient ⟶ Q.ambient)
    (x : T ⊗[R] P.ambient) :
    (P.extendLinear S (Q := Q) k).hom.baseChange T (P.expand S T x) =
      Q.expand S T (k.hom.baseChange T x) := by
  change (k.hom.baseChange S).baseChange T
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P.ambient).symm x) = _
  rw [LinearMap.baseChange_baseChange, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

end Presentation

namespace Ambient

variable {P Q : Presentation R}

/-- Every ambient output of the changed table agrees with the old output
at the corresponding tensor, including inputs outside the equation carrier. -/
theorem change_app (F : Ambient P Q) (x : T ⊗[R] P.ambient) :
    (F.change S).operation.app T (P.expand S T x) =
      Q.expand S T (F.operation.app T x) := by
  obtain ⟨y, hy⟩ := (Q.expand S T).surjective ((F.change S).operation.app T (P.expand S T x))
  rw [← hy]
  apply congrArg (Q.expand S T)
  apply (Q.evaluation T).injective
  apply AlgHom.ext
  intro p
  rw [← Q.evaluation_expand S y, hy, ambient_eval (P.change S) (Q.change S),
    AlgHom.comp_apply, change_operation, extendAmbient_apply, P.evaluation_expand S,
    ambient_eval P Q, AlgHom.comp_apply]

/-- When the original operation is an arbitrary linear comparison, the
changed graph is read from its actual base change as a module map. -/
theorem change_linear (F : Ambient P Q) (k : P.ambient ⟶ Q.ambient)
    (h : F.operation = (ProjectiveTests.LinearGraph.read k).graph) :
    (F.change S).operation =
      (ProjectiveTests.LinearGraph.read (P.extendLinear S (Q := Q) k)).graph := by
  apply ProjectiveTests.Graph.ext
  intro A x
  letI : Algebra R A := Algebra.compHom A (algebraMap R S)
  letI : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨y, rfl⟩ := (P.expand S A).surjective x
  rw [change_app S F, h, ProjectiveTests.LinearGraph.read_app,
    ProjectiveTests.LinearGraph.read_app, Presentation.extendLinear_expand]

end Ambient

end

end SHIGURE.Reconstruction.ProjectiveEquation
