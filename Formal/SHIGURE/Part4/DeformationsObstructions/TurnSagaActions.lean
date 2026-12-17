import Formal.SHIGURE.Part4.DeformationsObstructions.TurnReadData
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnActLaws
import Formal.SHIGURE.Part4.DeformationsObstructions.TurnShiftOrbit
import Formal.SHIGURE.Part4.DeformationsObstructions.SagaActionData

/-! # Deriving hypotheses one through three of Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable [NeZero m] {G : Graph V E} (c : E → ZMod m)
  {U : I → Set (V ⊕ E)} (H : G.Cover U)

/-- Compatibility on the generator is composition of actual permutations. -/
theorem beta_letter (X : (Region U)ᵒᵖ) (s : atoms m X.unop.val) (x : G.State c X.unop.val) :
    G.evaluateState c _ (act (FreeAbelianGroup.of s) x) =
      G.translate c U X ((reading m U).chi X s) (G.evaluateState c _ x) := by
  rw [act_of]
  apply Subtype.ext
  funext v
  rw [translate_apply,chi_apply]
  exact atZero_mul _ _

/-- The original permutation states and the separately defined equation lifts,
with their actions and the comparison constructed from the given edge labels. -/
def actions : Saga.Actions (reading m U) where
  X := G.semantic c U
  Y := G.equationLifts c U
  β X := G.evaluateState c X.unop.val
  natural _ _ := rfl
  words X := G.wordAction c X.unop.val
  shifts X := G.shifts c U X
  word_map f g x := cut_act (leOfHom f.unop) g x
  shift_map f q x := G.cut_translate c U _ f q x
  trivial _ g h x := act_trivial g h x
  move X x y := transitive (H.region X.unop) (H.all_connected _) x y
  orbit X y := G.orbit c U X H y
  generator X d x := beta_letter c X d x

end Graph
end SHIGURE.Rotation
