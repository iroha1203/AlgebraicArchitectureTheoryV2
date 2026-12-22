import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientPresentation
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTensorGraphs
import Formal.SHIGURE.Part2.MinimalRing.DualBaseChangeEquiv

/-! # Projective equation points as elements of the actual ambient tensor

## Implementation notes

The coordinate pairing here is scalar extension of the biduality map,
followed by the finite projective dual comparison of Part 2. The formula
on pure tensors identifies this equivalence with the usual evaluation.
Functoriality refers to the original tensor tests of Theorem 22.2a.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation.Presentation

open CategoryTheory MinimalRing
open scoped TensorProduct

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] (P : Presentation R)

/-- Actual scalar-extended points give all assignments of the linear forms. -/
def pair (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] P.ambient ≃ₗ[S] P.Tuple S :=
  (((Module.evalEquiv R P.ambient).baseChange R S _ _).trans
    (dualBaseChangeEquiv (R := R) (T := S) (M := Module.Dual R P.ambient))).trans
      (LinearMap.liftBaseChangeEquiv S).symm

/-- The base-changed point acts by the ordinary dual pairing. -/
theorem pair_tmul (s : S) (m : P.ambient) (l : Module.Dual R P.ambient) :
    P.pair S (s ⊗ₜ[R] m) l = s * algebraMap R S (l m) := by
  change dualBaseChangeMap (R := R) (T := S) (Module.Dual R P.ambient)
    (s ⊗ₜ[R] Module.Dual.eval R P.ambient m) (1 ⊗ₜ[R] l) = _
  rw [dualBaseChangeMap_tmul, Module.Dual.eval_apply, smul_eq_mul, Algebra.smul_def, mul_one]

/-- Pairing commutes with the original scalar extension of test inputs. -/
theorem pair_push (f : S →ₐ[R] T) (x : S ⊗[R] P.ambient) :
    P.pair T (ProjectiveTests.push P.ambient f x) = f.toLinearMap.comp (P.pair S x) := by
  apply LinearMap.ext
  intro l
  change P.pair T (ProjectiveTests.push P.ambient f x) l = f (P.pair S x l)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul s m => rw [ProjectiveTests.push_tmul, pair_tmul, pair_tmul, map_mul, f.commutes]

/-- An arbitrary comparison of ambient modules precomposes the linear forms
by that comparison, with no invertibility restriction. -/
theorem pair_map {Q : Presentation R} (k : P.ambient ⟶ Q.ambient)
    (x : S ⊗[R] P.ambient) :
    Q.pair S (k.hom.baseChange S x) = (P.pair S x).comp k.hom.dualMap := by
  apply LinearMap.ext
  intro l
  change Q.pair S (k.hom.baseChange S x) l = P.pair S x (k.hom.dualMap l)
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul s m => rw [LinearMap.baseChange_tmul, pair_tmul, pair_tmul]; rfl

/-- The subfunctor of the actual ambient module cut out by the equations. -/
abbrev Solution (S : Type u) [CommRing S] [Algebra R S] :=
  {x : S ⊗[R] P.ambient // P.Holds (P.pair S x)}

/-- No equations or solutions are lost by using assignments on the dual. -/
def solutions (S : Type u) [CommRing S] [Algebra R S] :
    P.Solution S ≃ P.Point S :=
  Equiv.subtypeEquiv (P.pair S).toEquiv (fun _ => Iff.rfl)

/-- Read the scalar-extended module element specified by an equation point. -/
def tensor (x : P.Point S) : S ⊗[R] P.ambient := (P.pair S).symm x.val

/-- Recover every coordinate of that tensor.
Simplification cancels pairing with tensor reconstruction, leaving the assignment. -/
@[simp] theorem pair_tensor (x : P.Point S) : P.pair S (P.tensor x) = x.val :=
  (P.pair S).apply_symm_apply x.val

/-- The tensor of any represented point is an actual solution. -/
theorem holds_pair_tensor (x : P.Point S) : P.Holds (P.pair S (P.tensor x)) :=
  (P.pair_tensor x).symm ▸ x.property

/-- The tensor map is the original point inclusion, and thus injective. -/
theorem tensor_injective : Function.Injective (P.tensor (S := S)) :=
  fun _ _ h => Subtype.ext ((P.pair S).symm.injective h)

/-- The tensor representation is natural in all test algebras. -/
theorem tensor_push (f : S →ₐ[R] T) (x : P.Point S) :
    P.tensor (P.push f x) = ProjectiveTests.push P.ambient f (P.tensor x) := by
  apply (P.pair T).injective
  rw [pair_tensor, pair_push, pair_tensor, push_val]

/-- The original tensors satisfying the equations represent exactly the
whole quotient algebra. -/
def tensorSubstitution (S : Type u) [CommRing S] [Algebra R S] :
    P.Solution S ≃ (P.Coord →ₐ[R] S) :=
  (P.solutions S).trans (P.pointEquiv S)

/-- The quotient algebra test realizes the full inclusion of the subfunctor. -/
theorem universal_tensor (x : P.Point S) :
    ProjectiveTests.push P.ambient (P.ev x) (P.tensor P.universal) = P.tensor x := by
  rw [← tensor_push, push_universal]

/-- The universal tensor has precisely the tautological coordinates. -/
theorem tensor_coord (l : Module.Dual R P.ambient) :
    P.pair P.Coord (P.tensor P.universal) l = P.coord l := by
  rw [pair_tensor, universal_val]

end

end SHIGURE.Reconstruction.ProjectiveEquation.Presentation
