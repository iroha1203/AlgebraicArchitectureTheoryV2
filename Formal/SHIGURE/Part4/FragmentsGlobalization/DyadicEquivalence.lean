import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicRetraction
import Formal.SHIGURE.Part4.FragmentsGlobalization.DyadicStage

/-! # Recovering actual retractions and protocol arrows -/

noncomputable section
namespace SHIGURE.Dyadic
universe u v w t r z
open Alternating
namespace Extension
variable (a : ℕ → ℤ)

open CategoryTheory SemanticChanges.AffineProtocol

/-- Extension agrees on every free generator. -/
theorem read_extend (c : Solutions (fun _ => 0) a) : read a (extend a c) = c := by
  apply Subtype.ext
  funext n
  change 0 + evaluate c.val (e ℤ n) = c.val n
  rw [zero_add,evaluate_e]

/-- The two values on each finite stage already determine a retraction. -/
theorem read_injective : Function.Injective (read a) := by
  intro f g h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨n,p,rfl⟩ := covered a x
  have t : f.val (sectionMap a (e ℤ n)) = g.val (sectionMap a (e ℤ n)) :=
    congrFun (congrArg Subtype.val h) n
  rw [stage_apply,map_add,map_add,f.property,g.property,map_smul,map_smul,map_smul,t]

/-- Retractions are in bijection with all solutions, including the empty case. -/
def solutions : Retractions a ≃ Solutions (fun _ => 0) a :=
  Equiv.ofBijective _ ⟨read_injective a,fun c => ⟨extend a c,read_extend a c⟩⟩

/-- The retraction corresponds to an actual semantic arrow of the native protocol. -/
def arrows : Retractions a ≃ (fixedModel ℤ (fun _ => 0) ⟶ fixedModel ℤ a) :=
  (solutions a).trans protocolHomEquiv.symm

end Extension

end SHIGURE.Dyadic
