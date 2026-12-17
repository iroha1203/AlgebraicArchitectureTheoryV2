import Formal.SHIGURE.Part4.Ariadne.ReplacementPairData
import Formal.SHIGURE.Part4.Ariadne.PathSeamData

/-! # Testing the strict comparison of Corollary 11.25 on the two-edge path -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open TwoStep AffineTower

/-- A genuine compatible pair exists even at empty scope. -/
def witness : Pairs design diagram ∅ (part false) (part true) :=
  (project design diagram ∅ (part false) (part true)).obj baseRepair

/-- A nonzero shift on the first edge gives a full-scope pair whose
left member cannot be used in the same pullback at empty scope. -/
theorem forbidden :
    ∃ x : Pairs design diagram Set.univ (part false) (part true),
      x.left ∉ StrictPair.allowed (values design diagram (part false)) ∅ := by
  let z : TwoStep.Pairs Set.univ := ⟨(1,0),by simp⟩
  let a := (pairs Set.univ).symm z
  refine ⟨pair design diagram Set.univ (part false) (part true) a, ?_⟩
  intro h
  have h0 := (allowed design diagram ∅ (part false) _).mp h left rfl (by simp)
  have e : a.op e1 = (selection ops ops).base e1 :=
    (LocalRepair.ofGlobal_op ((relax design diagram Set.univ).obj a) (part false)
      ⟨e1,rfl⟩).symm.trans h0
  rw [base] at e
  have t := pair_apply Set.univ z e1 0
  change (show F ≃ᵃ[F] F from a.op e1) 0 = 0 + (1 : F) at t
  rw [e,zero_add] at t
  exact zero_ne_one t

end SHIGURE.Ariadne.Replacement
