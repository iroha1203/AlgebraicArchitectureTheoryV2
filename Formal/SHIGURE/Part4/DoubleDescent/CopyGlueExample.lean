import Formal.SHIGURE.Part4.DoubleDescent.CopyGlueData
import Formal.SHIGURE.Part1.ContextExamples

/-! # Two identical frames and an inadmissible collapse on their intersection -/

noncomputable section
namespace SHIGURE.CopyGlue.Example
open AlgebraicGeometry CategoryTheory Chapter3.OmittedLaw SheafBridge CopyRead

/-- Two copies of the same context, including both operations. -/
def twice : DeclarationCover withoutLaw where
  Index := Bool
  piece _ := withoutLaw
  subset _ := le_rfl
  covers h := ⟨false, h⟩

variable (S : Scheme.{0})

/-- Use the same native structure on each piece and the actual Chapter 4 round trip. -/
def frames : Frames twice (decompose (U := withoutLaw) (B := S) (copied S primitiveModel)) where
  model _ := primitiveModel
  chart _ := (eqToIso (realize_decompose (U := withoutLaw) (B := S) (copied S primitiveModel))).symm

/-- Equal frames give the identity. The collapse is not a possible transition. -/
theorem contrast (x : S) :
    (step (frames S) x false true (le_refl withoutLaw) (le_refl withoutLaw)).hom =
      𝟙 (primitiveModel.restrict (le_refl withoutLaw)) ∧
    ¬ IsIso collapse := by
  constructor
  · exact step_unit (frames S) x (i := true) (le_refl withoutLaw)
  · intro h
    have e : collapse ≫ collapse = collapse := by
      apply DeclarationContext.Models.hom_ext
      intro s hs a
      rfl
    exact collapse_ne_id ((cancel_mono collapse).mp (e.trans (Category.id_comp _).symm))

end SHIGURE.CopyGlue.Example
