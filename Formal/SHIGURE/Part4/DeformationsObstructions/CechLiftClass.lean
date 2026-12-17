import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftTranslate
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftTriple
import Formal.SHIGURE.Part4.DeformationsObstructions.CechDiffComplex

/-! # Independence of the specified class in Theorem 12.5 -/

noncomputable section
namespace SHIGURE.Cech
open CategoryTheory Opposite
universe u v w t
variable {I : Type u} [LinearOrder I] {X : Type v} (U : I → Set X)
variable {U} {M : Coeff.{u,v,w} U}

namespace Lifts
variable (L : Lifts.{u,v,w,t} M)

/-- The actual cocycle of the chosen lifts. -/
def marked (p : L.Choices) : (delta M 1).ker := ⟨_, L.cocycle p⟩

/-- The Čech class before comparing choices. -/
def obstruction (p : L.Choices) : H M 1 := classOf M 1 (L.marked p)

/-- The change of lifts has zero class with no divisibility assumption. -/
theorem independent (p q : L.Choices) : L.obstruction p = L.obstruction q := by
  obtain ⟨a,rfl⟩ := L.exists_translate q p
  unfold obstruction
  rw [← sub_eq_zero, ← map_sub, classOf_zero]
  refine ⟨a,?_⟩
  change delta M 0 a = L.difference (L.translate q a) - L.difference q
  rw [difference_translate,add_sub_cancel_left]

/-- The canonical specified class, independent of the chosen representatives. -/
def specified : H M 1 := L.obstruction L.choose

/-- Any family of local representatives computes the specified class. -/
theorem compute (p : L.Choices) : L.specified = L.obstruction p :=
  L.independent _ p

end Lifts

end SHIGURE.Cech
