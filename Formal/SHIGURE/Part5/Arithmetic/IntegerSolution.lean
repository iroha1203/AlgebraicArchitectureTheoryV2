import Formal.SHIGURE.Part5.Arithmetic.IntegerLaw
import Formal.SHIGURE.Part5.Arithmetic.IntegerDoubleMap
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery

/-!
# 例16.30　生成比較と修復の正負例

## Implementation notes

面のない場合と同じ算術だけでは、修復の存在との同値を確認できない。第11章の実際の修復から許可補正を読み戻し、同じ元の塔と比較先で存在を判別する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 に 3 セルはないので、面の比較の整合条件は空。 -/
theorem coherent (t : ℤ) : (diagram t).Coherent := fun g => Empty.elim g

/-- 例16.30 の 3 次の項は零。 -/
theorem C3_eq_bot (t : ℤ) : design.C3 (choice t) = ⊥ := by
  apply le_bot_iff.mp
  intro v _
  change v = 0
  funext g
  exact Empty.elim g

/-- 例16.30 で固定したループ、候補の順に整数輸送は −1,1,1。 -/
theorem transport (t m : ℤ) :
    (choice t).edgeRho (loop .a) (entry t vertex m) = entry t vertex (-m) ∧
    (choice t).edgeRho (loop .r) (entry t vertex m) = entry t vertex m ∧
    (choice t).edgeRho (loop .e) (entry t vertex m) = entry t vertex m := by
  refine ⟨(edgeRho_entry t (loop .a) m).trans ?_, (edgeRho_entry t (loop .r) m).trans ?_,
    (edgeRho_entry t (loop .e) m).trans ?_⟩
  · exact congrArg (entry t vertex) (neg_one_mul m)
  · exact congrArg (entry t vertex) (one_mul m)
  · exact congrArg (entry t vertex) (one_mul m)

/-- 例16.30 の両経路の輸送の一致。面比較の整合に式 (11.1) を使う。 -/
theorem transport_agrees (t : ℤ) (f : cells.F) :
    (choice t).rho (cells.left f) = (choice t).rho (cells.right f) :=
  (diagram t).rho_face f

/-- 例16.30 の原始操作を修復できることは、整数方程式が可解であることと同値。 -/
theorem repair_iff (t : ℤ) :
    Nonempty (Repair (diagram t) design Set.univ) ↔ ∃ m : ℤ, -2*m = t := by
  constructor
  · rintro ⟨A⟩
    obtain ⟨m,hm⟩ := (edgeEquiv t).surjective A.solve.h
    exact ⟨m, (equation_iff t m).mp (by rw [hm]; exact A.solve.equation)⟩
  · rintro ⟨m,hm⟩
    exact ⟨(⟨edgeEquiv t m, (equation_iff t m).mpr hm⟩ :
      Solution (diagram t) design Set.univ).realize⟩

/-- 例16.30 の同じ比較の始域では整数修復がなく、終域では修復がある。 -/
theorem repair_test :
    ¬ Nonempty (Repair (diagram 1) design Set.univ) ∧
    Nonempty (Repair (diagram (2*1)) design Set.univ) := by
  refine ⟨?_, ⟨targetRepair⟩⟩
  rw [repair_iff]
  omega

end SHIGURE.Ariadne.IntegerAffine
