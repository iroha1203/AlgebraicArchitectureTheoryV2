import Formal.SHIGURE.Part3.QuotientsSymmetry.FinalBehavior
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Recovery of finite projective state modules

The final comparison of §9.8 uses the two all-word maps from §23.4.
A functional from any single output word vanishes on the behavior kernel.
The direct sum and dual surjectivity extend this vanishing to the whole state
dual, which separates points of a finite projective module over the base ring.
-/

noncomputable section

open CategoryTheory
open scoped DirectSum

namespace SHIGURE.FinalBehavior

universe u

variable {R C : Type u} [CommRing R] [Category.{u} C]
variable {E J Q : C → Type u}
variable [∀ s, AddCommGroup (E s)] [∀ s, Module R (E s)]
variable [∀ s, AddCommGroup (J s)] [∀ s, Module R (J s)]
variable [∀ s, AddCommGroup (Q s)] [∀ s, Module R (Q s)]

/-- §9.8: the Part II all-word reachability hypothesis fills the reachable submodule. -/
theorem reachableSubmodule_eq_top_of_allWordReach_surjective
    (A : LinearRealization (R := R) E J Q) (s : C)
    (h : Function.Surjective (MinimalRing.allWordReachMap A.toPart2 s)) :
    reachableSubmodule A s = ⊤ :=
  (part2_reach_range_eq A s).symm.trans (LinearMap.range_eq_top.mpr h)

/-- §9.8: every finite sum of output-word functionals in the actual Part II dual
observation map vanishes on a state with zero all-path behavior. -/
theorem allWordDualObservation_annihilates_kernel (A : LinearRealization (R := R) E J Q) (s : C)
    (x : E s) (hx : x ∈ LinearMap.ker (linearBehavior A s))
    (v : ⨁ w : Minimal.OutputWord (fun a b : C => a ⟶ b) s, Module.Dual R (Q w.1)) :
    MinimalRing.allWordDualObservationMap A.toPart2 A.observe s v x = 0 := by
  classical
  induction v using DirectSum.induction_on with
  | zero => rw [map_zero]; rfl
  | of w φ =>
    change MinimalRing.allWordDualObservationMap A.toPart2 A.observe s
      (DirectSum.lof R _ (fun w : Minimal.OutputWord (fun a b : C => a ⟶ b) s =>
        Module.Dual R (Q w.1)) w φ) x = 0
    unfold MinimalRing.allWordDualObservationMap
    rw [DirectSum.toModule_lof]
    change φ (A.observe w.1 ((MinimalRing.evaluate A.toPart2 w.2) x)) = 0
    rw [evaluate_part2_eq]
    have hp := congrFun (show linearBehavior A s x = 0 from hx) ⟨w.1, pathOfWord w.2⟩
    change A.observe w.1 (A.act (pathOfWord w.2) x) = 0 at hp
    rw [hp, map_zero]
  | add v w hv hw =>
    rw [map_add, LinearMap.add_apply, hv, hw, add_zero]

/-- §9.8, last paragraph: for the finite locally free affine carrier, surjectivity
of the actual all-word dual observation forces the full behavior kernel to vanish. -/
theorem linearBehavior_ker_eq_bot_of_allWordDual_surjective
    (A : LinearRealization (R := R) E J Q) (s : C) [Module.Finite R (E s)] [Module.Projective R (E s)]
    (h : Function.Surjective (MinimalRing.allWordDualObservationMap A.toPart2 A.observe s)) :
    LinearMap.ker (linearBehavior A s) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  apply (Module.evalEquiv R (E s)).injective
  apply LinearMap.ext
  intro φ
  obtain ⟨v, rfl⟩ := h φ
  change _ = (MinimalRing.allWordDualObservationMap A.toPart2 A.observe s v) 0
  rw [map_zero]
  exact allWordDualObservation_annihilates_kernel A s x hx v

/-- The carrier recovery of §9.8 from the two surjectivities of §23.4.
The equivalence sends the class of each reachable vector to that same vector. -/
def linearObservationQuotientEquivCarrier (A : LinearRealization (R := R) E J Q) (s : C)
    [Module.Finite R (E s)] [Module.Projective R (E s)]
    (hr : Function.Surjective (MinimalRing.allWordReachMap A.toPart2 s))
    (ho : Function.Surjective (MinimalRing.allWordDualObservationMap A.toPart2 A.observe s)) :
    LinearObservationQuotient A s ≃ₗ[R] E s := by
  have hk := linearBehavior_ker_eq_bot_of_allWordDual_surjective A s ho
  have hres : LinearMap.ker (restrictedLinearBehavior A s) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    exact Subtype.ext (LinearMap.ker_eq_bot'.mp hk x.1 hx)
  exact ((LinearMap.ker (restrictedLinearBehavior A s)).quotEquivOfEqBot hres).trans
    ((LinearEquiv.ofEq _ _ (reachableSubmodule_eq_top_of_allWordReach_surjective A s hr)).trans
      (Submodule.topEquiv (R := R) (M := E s)))

/-- On representatives, the recovered carrier of §9.8 retains the original state. -/
theorem linearObservationQuotientEquivCarrier_mk (A : LinearRealization (R := R) E J Q) (s : C)
    [Module.Finite R (E s)] [Module.Projective R (E s)]
    (hr : Function.Surjective (MinimalRing.allWordReachMap A.toPart2 s))
    (ho : Function.Surjective (MinimalRing.allWordDualObservationMap A.toPart2 A.observe s))
    (x : reachableSubmodule A s) :
    linearObservationQuotientEquivCarrier A s hr ho (Submodule.Quotient.mk x) = x.1 := rfl

end SHIGURE.FinalBehavior
