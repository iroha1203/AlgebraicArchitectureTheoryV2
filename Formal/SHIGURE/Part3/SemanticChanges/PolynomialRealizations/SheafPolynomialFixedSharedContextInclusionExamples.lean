import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedContextLawExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedMixedTransport

/-! # Check the two inclusion maps on the Part I swap of Theorem 7.6 -/

namespace SHIGURE.SemanticChanges.ContextLawExamples
open CategoryTheory PolynomialRealizations.FixedShared

local notation "I" => 𝟭 (SingleObj changes)
local notation "pt" => SingleObj.star changes
local notation "J" => 𝟭 (Functor.Fiber I pt)
local notation "inc" => Functor.Fiber.fiberInclusion (p := I) (S := pt)

/-- Fix the full model using the identity reduct. Both inclusion maps of
Construction 7.4 read the same change, as required by Theorem 7.6. -/
theorem inclusion : ContextInclusionLaw I I I I I I rfl rfl pt pt I I
    (Iso.refl I) J J (Iso.refl inc) (Iso.refl inc) (Iso.refl _) := by
  intro M
  exact (Category.id_comp _).trans (Category.id_comp _).symm

/-- Theorem 7.6 detects insertion of the Part I swap into the ambient
comparison while the fixed comparison and the two inclusions are unchanged. -/
theorem not_inclusion : ¬ ContextInclusionLaw I I I I I I rfl rfl pt pt I I
    twist J J (Iso.refl inc) (Iso.refl inc) (Iso.refl _) := by
  intro h
  have bad := h ⟨pt, rfl⟩
  change 𝟙 pt ≫ 𝟙 pt = (show pt ⟶ pt from flip) ≫ 𝟙 pt at bad
  rw [Category.id_comp, Category.comp_id] at bad
  exact Bool.false_ne_true (congrArg (fun f : changes => f.val.hom.onSort false false) bad)

end SHIGURE.SemanticChanges.ContextLawExamples
