import Formal.SHIGURE.Part5.Arithmetic.PrimitiveMap
import Formal.SHIGURE.Part5.Arithmetic.IntegerSolution

/-!
# 定理16.29　例16.30 の核写像と面の不一致

## Implementation notes

同じ始域と終域で二倍比較の核写像と零写像を比べる。どちらも辺輸送と可換するが、面の不一致を保つという後段の条件は二倍比較に固有である。
-/

noncomputable section
namespace SHIGURE.Ariadne.Integral
open IntegerAffine TowerMap

/-- 例16.30 の二倍比較で、定理16.29 の経路和の可換性を実際の左路に適用する。 -/
theorem double_path (c : (choice 1).C1) (f : cells.F) :
    let φ := phi triple (choice 1) (choice (2*1))
    φ (cells.tgt f) ((choice 1).T c (cells.left f)) =
      (choice (2*1)).T (atEnds φ (fun e : Edge _ => e.2.1) c) (cells.left f) :=
  send_pathSum _ (fun e a => (preserves 1).rho e.2.2.toPath a) c _

/-- 例16.30 で零写像も辺の核輸送を保つ。 -/
theorem zero_edge (e : Edge (Quiver.SingleObj Name)) (a : (choice 1).A e.1) :
    (0 : (choice 1).A e.2.1 →+ (choice (2*1)).A e.2.1) ((choice 1).edgeRho e a) =
      (choice (2*1)).edgeRho e 0 :=
  (map_zero _).symm

/-- 定理16.29 の欠陥保存の正負例。零写像では非零の目標欠陥に届かない。 -/
theorem defect_test (f : cells.F) :
    phi triple (choice 1) (choice (2*1)) (cells.tgt f) ((diagram 1).delta f) =
      (diagram (2*1)).delta f ∧
    (0 : (choice 1).A (cells.tgt f) →+ (choice (2*1)).A (cells.tgt f))
        ((diagram 1).delta f) ≠ (diagram (2*1)).delta f := by
  refine ⟨(preserves 1).delta f, ?_⟩
  rw [delta, delta]
  change 0 ≠ entry _ _ _
  rw [← map_zero (entry (2*1) (cells.tgt f)), Ne, (entry _ _).injective.eq_iff]
  decide

end SHIGURE.Ariadne.Integral
