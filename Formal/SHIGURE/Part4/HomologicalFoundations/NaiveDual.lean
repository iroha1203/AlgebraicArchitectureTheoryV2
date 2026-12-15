import Formal.SHIGURE.Part4.HomologicalFoundations.NaiveComplex

/-!
# Dual differential of (C.1) and the obstruction module

Implementation notes. These are the two cohomology groups obtained by
mapping the two-term presentation complex into a module in degree zero.
-/

noncomputable section
namespace SHIGURE.Conormal
open Algebra Algebra.Extension
universe u
variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  (P : Extension.{u} k A) (M : Type u) [AddCommGroup M] [Module A M]

/-- Dual of the conormal differential in Lemma C.1. -/
def dual : (P.CotangentSpace →ₗ[A] M) →ₗ[A] (P.Cotangent →ₗ[A] M) :=
  P.cotangentComplex.lcomp A M

/-- The dual map is precomposition with the actual chain differential. -/
theorem dual_apply (h : P.CotangentSpace →ₗ[A] M) (x : P.Cotangent) :
    dual P M h x = h ((complex P).d 1 0 x) := by
  rw [complex_d]
  rfl

/-- The cokernel in Lemma C.1 receiving the residual map of Theorem 12.2. -/
abbrev Obstruction := (P.Cotangent →ₗ[A] M) ⧸ LinearMap.range (dual P M)

/-- The class of a linear residual map on the conormal module. -/
def obstruction : (P.Cotangent →ₗ[A] M) →ₗ[A] Obstruction P M :=
  (LinearMap.range (dual P M)).mkQ

/-- Triviality is equivalent to correction by a map on differentials. -/
theorem obstruction_zero_iff (r : P.Cotangent →ₗ[A] M) :
    obstruction P M r = 0 ↔ ∃ h : P.CotangentSpace →ₗ[A] M, h.comp P.cotangentComplex = r :=
  Submodule.Quotient.mk_eq_zero _

end SHIGURE.Conormal
