import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalClassification
import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolStage

/-! # Arbitrary terminal lifts on every finite stage -/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open MvPolynomial TrivSqZeroExt
open scoped DualNumber
variable (a : ℕ → ℤ)

open SemanticChanges.AffineProtocol.FiniteFragment

/-- All states reduce to the original identity whenever the terminal
translation reduces to zero. -/
theorem finite_lift (n : ℕ) (t : Thick a) (ht : reduce a t = 0) :
    ∃ g : Protocol.Stage (algebraMap S (Thick a) ∘ y) n,
      Protocol.terminal _ n g = t ∧
      ∀ (i : Fin (n+1)) (x : Thick a), reduce a (stateValue g i x) = reduce a x := by
  obtain ⟨g,h⟩ := (Protocol.terminal (algebraMap S (Thick a) ∘ y) n).surjective t
  refine ⟨g,h,?_⟩
  have zero (i : Fin (n+1)) : reduce a (stateValue g i 0) = 0 := by
    induction i using Fin.reverseInduction with
    | last => exact (congrArg (reduce a) h).trans ht
    | cast i ih =>
      have k := congrArg (reduce a) (extracted_solution g i)
      simp only [Function.comp_apply,map_sub,map_mul,map_ofNat,ih,
        mul_zero,sub_zero,variable_value] at k
      exact k
  intro i x
  rw [state_normalForm g i x,map_add,zero,add_zero]

end SHIGURE.Universal
