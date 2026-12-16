import Formal.SHIGURE.Part4.DoubleDescent.NativeDescentTransition

/-! # Choosing carriers and comparing all local trivializations (Theorem 10.3) -/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (cover : DeclarationCover U)
  (A : Data (modelPresheaf P) cover.piece)
  (s : P.signature.SortType)

/-- Choose one of the actual local carriers for every retained sort.
Omitted sorts have the same singleton convention as the Chapter 3 reduct. -/
def carrier : Type u := by
  classical
  exact if h : Declaration.sort s ∈ U.declarations then
    (pieceModel cover A (cover.index h)).obj.carrier s else PUnit

/-- The chosen global carrier agrees with the selected patch. -/
theorem carrier_chosen (h : Declaration.sort s ∈ U.declarations) :
    carrier cover A s = (pieceModel cover A (cover.index h)).obj.carrier s := by
  classical
  rw [carrier, dif_pos h]

/-- Omitted sorts contribute no extra data. -/
theorem carrier_omitted (h : Declaration.sort s ∉ U.declarations) :
    carrier cover A s = PUnit := by
  classical
  rw [carrier, dif_neg h]

variable {i j : cover.Index}
  (hi : Declaration.sort s ∈ (cover.piece i).declarations)
  (hj : Declaration.sort s ∈ (cover.piece j).declarations)

/-- Each prescribed transition on a retained sort is an equivalence. -/
def transfer :
    (pieceModel cover A j).obj.carrier s ≃ (pieceModel cover A i).obj.carrier s where
  toFun := transition cover A s hi hj
  invFun := transition cover A s hj hi
  left_inv x := (transition_comp cover A s hj hi hj x).trans (transition_self cover A s hj x)
  right_inv x := (transition_comp cover A s hi hj hi x).trans (transition_self cover A s hi x)

/-- The identification from patch i to the chosen carrier in Theorem 10.3. -/
def identify : (pieceModel cover A i).obj.carrier s ≃ carrier cover A s :=
  (transfer cover A s (cover.mem_index (cover.subset i hi)) hi).trans
    (Equiv.cast (carrier_chosen cover A s (cover.subset i hi)).symm)

/-- Equation for the chosen trivializations at every pairwise overlap. -/
theorem identify_transition (x : (pieceModel cover A j).obj.carrier s) :
    identify cover A s hi (transition cover A s hi hj x) = identify cover A s hj x := by
  simp only [identify, Equiv.trans_apply, transfer, Equiv.coe_fn_mk, transition_comp]

/-- The original overlap map is recovered from the two specified identifications. -/
theorem identify_symm (x : (pieceModel cover A j).obj.carrier s) :
    (identify cover A s hi).symm (identify cover A s hj x) = transition cover A s hi hj x :=
  (identify cover A s hi).symm_apply_eq.mpr (identify_transition cover A s hi hj x).symm

end SHIGURE.Inclusion.Native
