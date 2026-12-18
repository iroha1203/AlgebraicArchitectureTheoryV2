import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicLift
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # Retractions of the primitive extension and their equations -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

open SemanticChanges.AffineProtocol

/-- Actual linear retractions of the inclusion. -/
abbrev Retractions := {f : E a →ₗ[ℤ] ℤ // ∀ m, f (includeInt a m) = m}

/-- Read the full sequence of generator values of the retraction. -/
def read (f : Retractions a) : Solutions (fun _ => 0) a := by
  refine ⟨fun n => f.val (sectionMap a (e ℤ n)),(zero_source_solution_iff _ _).mpr ?_⟩
  intro n
  have h := congrArg f.val (step a n)
  rw [map_sub,map_smul, f.property] at h
  exact h

/-- The source equation says precisely that the functional annihilates
the graph of the relations. -/
theorem compatible_functional (c : Solutions (fun _ => 0) a) :
    (evaluate c.val).comp (b ℤ) = evaluate a := by
  apply (Finsupp.lift ℤ ℤ ℕ).symm.injective
  funext n
  change evaluate c.val (b ℤ (e ℤ n)) = evaluate a (e ℤ n)
  rw [relation,map_sub,map_smul,evaluate_e,evaluate_e,evaluate_e]
  exact (zero_source_solution_iff a c.val).mp c.property n

/-- Extend a solution by giving the distinguished generator value one. -/
def extend (c : Solutions (fun _ => 0) a) : Retractions a := by
  let f := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).coprod (evaluate c.val)
  have h : LinearMap.range (relations a) ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    change -evaluate a x + evaluate c.val (b ℤ x) = 0
    have eq : evaluate c.val (b ℤ x) = evaluate a x :=
      LinearMap.congr_fun (compatible_functional a c) x
    rw [eq,neg_add_cancel]
  refine ⟨(LinearMap.range (relations a)).liftQ f h,fun m => ?_⟩
  change m + evaluate c.val 0 = m
  rw [map_zero,add_zero]

end Extension

end SHIGURE.Dyadic
