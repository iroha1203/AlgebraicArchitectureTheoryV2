import Formal.SHIGURE.Part5.Diagnostics.GlobalQuot
import Formal.SHIGURE.Part5.Diagnostics.GlobalCount

/-!
# 定理16.25　一次比較の必要十分条件と欠損

## Implementation notes

式(16.25a) を元の大域比較の核と余核に適用する。同型判定では有限次元性を使わず、欠損の数値化でのみ定義16.1 のラベルの有限性を使う。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect
namespace Area
variable (P : Area K T I) (Q : Area M U I) (k : Type r) [Field k]
    (m : CellMap K M) (ρ : T → U) (hm : m.Compatible)
    (hs : m.MapsSupport ρ P.support Q.support)
    (hv : ∀ l, Set.MapsTo ρ (P.values l) (Q.values l)) (A B : Set U)
    (ha : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv A))
    (hb : Function.Bijective (P.comparisonOne Q k m ρ hm hs hv B))

include ha hb in
/-- 定理16.25 の同型判定。局所の比較が同型のとき、零次比較の余核間の同型と
一次の交差で消える像が零であることが必要十分。 -/
theorem global_iff :
    Function.Bijective (P.comparisonOne Q k m ρ hm hs hv (A ∪ B)) ↔
      Function.Bijective (P.qMap Q k m ρ hm hs hv A B) ∧ P.lostSpace Q k m ρ hm hs hv A B = ⊥ := by
  rw [← Submodule.subsingleton_iff_eq_bot]
  exact Global.criterion _ _ (P.unionKernel Q k m ρ hm hs hv A B ha hb)
    _ _ (P.includeQ_injective Q k m ρ hm hs hv A B ha hb)
    (P.includeQ_projectZ_exact Q k m ρ hm hs hv A B ha hb) (P.projectZ_surjective Q k m ρ hm hs hv A B ha hb)

include ha hb in
/-- 定理16.25 の有限次元欠損。定義16.1 の有限セルと有限ラベルから有限次元性を得る。 -/
theorem global_defect [Finite I] :
    defect (P.comparisonOne Q k m ρ hm hs hv (A ∪ B)) =
      (Module.finrank k (LinearMap.ker (P.qMap Q k m ρ hm hs hv A B)),
        Module.finrank k (Coker (P.qMap Q k m ρ hm hs hv A B)) + Module.finrank k (P.lostSpace Q k m ρ hm hs hv A B)) := by
  haveI := P.finite_part k (ρ ⁻¹' (A ∪ B))
  exact Global.count _ _ (P.unionKernel Q k m ρ hm hs hv A B ha hb)
    _ _ (P.includeQ_injective Q k m ρ hm hs hv A B ha hb)
    (P.includeQ_projectZ_exact Q k m ρ hm hs hv A B ha hb) (P.projectZ_surjective Q k m ρ hm hs hv A B ha hb)

end Area

end SHIGURE.Diagnostic.Gluing
