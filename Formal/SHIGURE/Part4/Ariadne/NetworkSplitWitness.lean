import Formal.SHIGURE.Part4.Ariadne.NetworkSplitData
import Formal.SHIGURE.Part4.Ariadne.NetworkCountUpdate

/-! # The additional objects of Example 11.14 -/

noncomputable section
namespace SHIGURE.Ariadne.Network
open AffineTower Quiver

open CategoryTheory

/-- At the updated input, two distinct expansions are linked by
a reidentification because the first component alone controls it. -/
theorem two_expansions :
    ∃ a b' : Expanded 0 1 {b}, a ≠ b' ∧ Nonempty (a ⟶ b') := by
  obtain ⟨q,_⟩ := updated.1
  let E := contract 0 1 {b}
  refine ⟨E.symm (q,0), E.symm (q,1), ?_, ?_⟩
  · intro h
    exact zero_ne_one (congrArg Prod.snd (E.symm.injective h))
  · apply (contractHom 0 1 {b} _ _).symm.nonempty_congr.mp
    apply (nonempty_hom_iff_eq true 0 1 {b} _ _).mpr
    exact congrArg Prod.fst (E.apply_symm_apply (q,0)) |>.trans
      (congrArg Prod.fst (E.apply_symm_apply (q,1))).symm

end SHIGURE.Ariadne.Network
