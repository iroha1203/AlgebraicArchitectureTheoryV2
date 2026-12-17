import Formal.SHIGURE.Part4.Ariadne.ObserveFailurePair

/-! # Restriction of the real constant sheaf does not surject -/

noncomputable section
namespace SHIGURE.Ariadne.Observation.Line
open CategoryTheory TopCat TopologicalSpace Opposite
universe u
variable (k : Type u)

/-- The two components can have arbitrary values independently. -/
def two : Sections k punctured ≃ k × k :=
  (sections k punctured).trans (pairs k)

/-- In section coordinates the restriction is exactly the diagonal. -/
theorem diagonal (f : Sections k ⊤) :
    two k (restriction k f) = (whole k f, whole k f) := by
  obtain ⟨a,rfl⟩ := (whole k).symm.surjective f
  rw [Equiv.apply_symm_apply]
  change (sections k punctured (restriction k _) minus,
    sections k punctured (restriction k _) plus) = _
  rw [restriction_apply,restriction_apply]
  change (sections k ⊤ ((sections k ⊤).symm (LocallyConstant.const _ a)) _,
    sections k ⊤ ((sections k ⊤).symm (LocallyConstant.const _ a)) _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- In particular this holds for the constant sheaf of any field. -/
theorem not_surjective [Nontrivial k] : ¬ Function.Surjective (restriction k) := by
  intro h
  obtain ⟨a,b,hab⟩ := exists_pair_ne k
  obtain ⟨f,hf⟩ := (two k).surjective.comp h (a,b)
  change two k (restriction k f) = _ at hf
  rw [diagonal] at hf
  exact hab ((congrArg Prod.fst hf).symm.trans (congrArg Prod.snd hf))

end SHIGURE.Ariadne.Observation.Line
