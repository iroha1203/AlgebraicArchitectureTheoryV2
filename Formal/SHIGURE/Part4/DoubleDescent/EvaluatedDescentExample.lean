import Formal.SHIGURE.Part4.DoubleDescent.EvaluatedDescentData
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentExample

/-! # Retaining a nonidentity comparison of allowed values in Theorem 10.8 -/

noncomputable section
namespace SHIGURE.EvaluatedDescent.Example
open CategoryTheory CategoryTheory.Limits MarkedDescent.Example
universe u v w t i j k l m n p q

/-- Evaluate two labels against the unrestricted groupoid of two-label comparisons. -/
def point : CategoricalPullback (𝟭 (Core Type)) (𝟭 (Core Type)) :=
  ⟨labels, labels, Iso.refl _⟩

/-- The simultaneous swap is an actual automorphism. -/
def both : point ⟶ point :=
  ⟨swap.hom, swap.hom, (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- The same record swap with the value comparison erased fails to commute. -/
theorem no_erasure : ¬ ∃ f : point ⟶ point, f.fst = both.fst ∧ f.snd = 𝟙 labels := by
  rintro ⟨f, h, k⟩
  have r := f.w
  rw [h, k] at r
  have g := congrArg (fun a : labels ⟶ labels => a.iso.hom true) r
  change false = true at g
  contradiction

end SHIGURE.EvaluatedDescent.Example
