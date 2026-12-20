import Formal.SHIGURE.Part6.RepairObservation.Network.Primitive
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Matrix.Mul

/-! # Reading the finite columns of (21.2)

## Implementation notes

The sampling function takes only an evaluator. Subtracting its value at zero
from each sampled basis value removes the unknown translation. A separate
linear-map lemma proves correctness, so the matrix computation never requests
a basis of an abstract module or an inverse to an evaluation oracle.
The analogous calculation with finite parameter charts gives all
input coefficients, including on translates of linear subspaces.
-/

namespace SHIGURE.Ariadne.Network
universe u i j w t r s
variable {R : Type u} [CommRing R] {ι : Type i} {κ : Type j} [DecidableEq ι]

/-- The matrix extracted from evaluations at the origin and standard vectors. -/
def sampleMatrix (f : (ι → R) → κ → R) : Matrix κ ι R :=
  Matrix.of fun a b => (f (Pi.single b 1) - f 0) a

/-- Each column is the observed difference at precisely one basis vector. -/
theorem sampleMatrix_apply (f : (ι → R) → κ → R) (a : κ) (b : ι) :
    sampleMatrix f a b = f (Pi.single b 1) a - f 0 a := rfl

/-- Basis evaluation determines the linear part of a translated operation.
The output index type need not be finite. -/
theorem sampleMatrix_mulVec [Fintype ι] (M : (ι → R) →ₗ[R] (κ → R))
    (u : κ → R) (x : ι → R) :
    (sampleMatrix (fun y => M y + u)).mulVec x = M x := by
  have expand : ∑ b, x b • (Pi.single b 1 : ι → R) = x := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_rhs => rw [← expand, map_sum]
  funext a
  rw [Finset.sum_apply]
  change ∑ b, sampleMatrix (fun y => M y + u) a b * x b = _
  apply Finset.sum_congr rfl
  intro b _
  rw [sampleMatrix_apply, map_zero, zero_add, Pi.add_apply, add_sub_cancel_right,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Sampling a translated affine parameter chart recovers every
direction in its range, including the charts of known-information fibers. -/
theorem sampleChart_mulVec [Fintype ι]
    {P : Type*} [AddCommGroup P] [Module R P]
    (f : P → κ → R) (C : P →ₗ[R] (κ → R))
    (aff : ∀ v, f v = f 0 + C v) (v₀ : P) (H : (ι → R) →ₗ[R] P) (x : ι → R) :
    (sampleMatrix (fun y => f (v₀ + H y))).mulVec x = C (H x) := by
  have h : (fun y => f (v₀ + H y)) = fun y => C.comp H y + f v₀ := by
    funext a
    rw [aff (v₀ + H a), map_add, LinearMap.comp_apply, aff v₀, ← add_assoc, add_comm]
  rw [h]
  exact sampleMatrix_mulVec (C.comp H) (f v₀) x

namespace Primitives
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {P : Type*} [AddCommGroup P] [Module R P] (D : Primitives R P (ι → R) K)

/-- The finite columns in Construction 21.1 recover the fixed action of
an edge from its values at *any* parameter, including an unknown input. -/
theorem sample_edge [Fintype ι] (v : P) (e : Edge V) (x : ι → R) :
    (sampleMatrix (D.edge v e)).mulVec x = D.M e x :=
  sampleMatrix_mulVec (D.M e).toLinearMap (D.translations v e) x

/-- The same finite readout applies to any composite word in (21.2). -/
theorem sample_path [Fintype ι] (v : P) {x y : V} (w : Quiver.Path x y) (a : ι → R) :
    (sampleMatrix (evaluate D.M (D.translations v) w)).mulVec a = linearPart D.M w a := by
  rw [show evaluate D.M (D.translations v) w =
    fun b => linearPart D.M w b + translation D.M w (D.translations v)
    from funext (evaluate_eq D.M (D.translations v) w)]
  exact sampleMatrix_mulVec (linearPart D.M w).toLinearMap _ a

section Parameter
variable [Fintype ι] (G : Primitives R P (κ → R) K)
  (v₀ : P) (H : (ι → R) →ₗ[R] P) (x : ι → R)

/-- Basis evaluations in the parameter chart recover the shift coefficient
of any edge at any chosen state. -/
theorem sample_translation (e : Edge V) (a : κ → R) :
    (sampleMatrix (fun y => G.edge (v₀ + H y) e a)).mulVec x = G.T (H x) e := by
  refine sampleChart_mulVec (fun v => G.edge v e a) ((LinearMap.proj e).comp G.T) ?_ v₀ H x
  intro v
  change G.edge v e a = G.edge 0 e a + G.T v e
  rw [G.edge_apply, G.edge_apply, map_zero, Pi.zero_apply, add_zero]

/-- The same parameter samples recover the specified comparison coefficients. -/
theorem sample_comparison (f : K.F) (a : κ → R) :
    (sampleMatrix (fun y => G.compare (v₀ + H y) f a)).mulVec x = G.C (H x) f := by
  refine sampleChart_mulVec (fun v => G.compare v f a) ((LinearMap.proj f).comp G.C) ?_ v₀ H x
  intro v
  change G.compare v f a = G.compare 0 f a + G.C v f
  rw [G.compare_apply, G.compare_apply, map_zero, Pi.zero_apply, add_zero, add_right_comm]

/-- Sampling actual discrepancies on a parameter chart recovers the same
input operator as the direct calculation from (21.2). -/
theorem sample_defect (f : K.F) :
    (sampleMatrix (fun y => G.delta (v₀ + H y) f)).mulVec x = G.defectMap (H x) f := by
  refine sampleChart_mulVec (fun v => G.delta v f) ((LinearMap.proj f).comp G.defectMap)
    ?_ v₀ H x
  intro v
  change G.delta v f = G.delta 0 f + G.defectMap v f
  rw [G.delta_zero, G.delta_affine, Pi.add_apply]

end Parameter

end Primitives
end SHIGURE.Ariadne.Network
