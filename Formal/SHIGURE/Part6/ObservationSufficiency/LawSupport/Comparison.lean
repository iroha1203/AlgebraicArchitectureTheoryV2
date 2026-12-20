import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Diagnostic
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Decompose

/-!
# 定理20.13　指定された Law 族の比較と全成分の支持比較

## Implementation notes

有限直和の座標を定義16.1 の二入力に適用する。ラベルの有限性は評価の値域の
大きさにかかわらず、有限 Source と有限個の式から従う。比較が全単射なら
個々の支持範囲の比較が全単射になることも同じ座標で示す。
-/

namespace SHIGURE.LawSupport.Primitive

open CategoryTheory Diagnostic HomologicalComplex
open scoped DirectSum
universe s u v w r t j
noncomputable section

variable {S L : Type s} {T : Type v} {U : Type w} {K M : Cells.{u}}
  (P : Primitive S T U K M) (k : Type r) [Field k]
  {W : L → Type t} [Finite L] (D : ReadingData.{s,t,j} S L W) (h : Sufficient D.value P.coarse)

/-- 定理20.13 の各発生ラベルの支持比較を直和して Law 値診断の一次比較を得る。 -/
theorem lawOne_sum
    (x : ⨁ a, ↥((((P.coarseInput D h).visible a).cochains k).homology 1)) :
    letI := (P.coarseInput D h).finite_labels
    P.lawOne k D h (sumH1 (P.coarseInput D h).visible k x) =
      sumH1 (P.fineInput D h).visible k
        (DirectSum.lmap (fun a => (homologyMap (Three.map (P.component k D h a)) 1).hom) x) := by
  letI := (P.coarseInput D h).finite_labels
  exact sumH1_map (P.component k D h) x

/-- 定理20.13 の固定した十分 Law 族での判定。実現値の全成分を検査すればよい。 -/
theorem lawOne_iff :
    Function.Bijective (P.lawOne k D h) ↔
      ∀ a, Function.Bijective (P.one k (P.region D a)) :=
  (blocks_iff (P.component k D h)).trans (forall_congr' (P.component_iff k D h))

/-- 定理20.13 の順方向。すべての支持で安全なら、指定 Law 値診断の一次比較は同型。 -/
theorem Safe.law {P : Primitive S T U K M} {k : Type r} [Field k] (hs : P.Safe k)
    (D : ReadingData.{s,t,j} S L W) (h : Sufficient D.value P.coarse) :
    IsIso (homologyMap (P.lawMap k D h) 1) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr ((P.lawOne_iff k D h).mpr fun _ => hs _)

end
end SHIGURE.LawSupport.Primitive
