import Formal.SHIGURE.Part4.Ariadne.LoopFixedTable

/-! # The free inserted vertex is essential in Example 11.17 -/

noncomputable section
namespace SHIGURE.Ariadne.DoubleLoop
open AffineTower Quiver

open CategoryTheory

/-- Any equivalence with the original repairs would preserve class counts,
which the pinned input violates at full permission. -/
theorem no_equivalence : IsEmpty (Pinned Set.univ ≌ Repairs Set.univ) := by
  constructor
  intro E
  let e : Quotient (isIsomorphicSetoid (Pinned Set.univ)) ≃
      Components diagram design Set.univ := {
    toFun := Quotient.map E.functor.obj fun _ _ ⟨f⟩ => ⟨E.functor.mapIso f⟩
    invFun := Quotient.map E.inverse.obj fun _ _ ⟨f⟩ => ⟨E.inverse.mapIso f⟩
    left_inv x := Quotient.inductionOn x fun a => Quotient.sound ⟨(E.unitIso.app a).symm⟩
    right_inv x := Quotient.inductionOn x fun a => Quotient.sound ⟨E.counitIso.app a⟩ }
  have h : (9 : Nat) = 3 := (congrArg (fun t => t.2.2.2) loop_table.2).symm.trans
    ((Nat.card_congr e).trans class_counts.2)
  exact (by decide : (9 : Nat) ≠ 3) h

end SHIGURE.Ariadne.DoubleLoop
