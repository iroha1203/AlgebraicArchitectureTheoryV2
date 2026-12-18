import Formal.SHIGURE.Part4.FragmentsGlobalization.DeterminationTail

/-! # The compatible family determined by an element of the stable stage

Proposition 13.9. The tail bijections supply the inverse on
sections. The standard limit in Type then gives the actual projection.
-/

noncomputable section
namespace SHIGURE.Determination
universe u v w t r z
open CategoryTheory Limits Opposite Solutions
namespace Stable
variable (F : ℕᵒᵖ ⥤ Type v) (N : ℕ)
  (h : ∀ n ≥ N, Function.Bijective (step F n))

/-- Consecutive terms agree, including the step just below N. -/
theorem adjacent (x : F.obj (op N)) (i : ℕ) :
    step F i (fill F N h x (i+1)) = fill F N h x i := by
  change restrict F (Nat.le_succ i) _ = _
  rcases le_or_gt N i with p|p
  · apply (bijective F N h p).injective
    rw [restrict_trans,fill_above,fill_above]
  rw [fill_below F N h x (Nat.succ_le_of_lt p),fill_below F N h x p.le,restrict_trans]

/-- The inverse to the stage evaluation at the level of sections. -/
def lift (x : F.obj (op N)) : F.sections := by
  refine ⟨fun j => fill F N h x j.unop,?_⟩
  intro i j f
  rw [show f = (homOfLE (leOfHom f.unop)).op from Subsingleton.elim _ _]
  exact descend F (adjacent F N h x) _

/-- Evaluation and reconstruction are mutually inverse, without
assuming that the stage itself is inhabited. -/
def sections : F.sections ≃ F.obj (op N) where
  toFun y := y.val (op N)
  invFun := lift F N h
  right_inv := fill_self F N h
  left_inv y := by
    apply Subtype.ext
    funext j
    change fill F N h (y.val (op N)) j.unop = _
    rcases le_total N j.unop with p|p
    · apply (bijective F N h p).injective
      rw [fill_above]
      exact (y.property (homOfLE p).op).symm
    rw [fill_below F N h _ p]
    exact y.property (homOfLE p).op

/-- The limit in Type with its actual projection. -/
def determine : limit F ≃ F.obj (op N) :=
  (Types.limitEquivSections F).trans (sections F N h)

/-- Proposition 13.9 uses the given projection, not only an abstract bijection. -/
theorem evaluation (x : limit F) : determine F N h x = limit.π F (op N) x := rfl

include h in
/-- All values extend to exactly one global solution. -/
theorem stable : Function.Bijective (limit.π F (op N)) :=
  (determine F N h).bijective

end Stable

end SHIGURE.Determination
