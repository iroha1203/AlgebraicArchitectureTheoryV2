import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Fiber
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Primitive

/-!
# 定理20.13　指定評価から生成される Law 値診断の比較

## Implementation notes

比較する二つの `Input` は同じ `ReadingData` から生成する。
細側の十分性は reading の分解から、ラベルごとの細い領域は粗い領域の逆像から得る。
細い領域を別に選ぶと、比較の成分が所定の支持比較となることを保証できない。
-/

namespace SHIGURE.LawSupport.Primitive

open CategoryTheory Diagnostic HomologicalComplex
universe s u v w r t j
noncomputable section

variable {S L : Type s} {T : Type v} {U : Type w} {K M : Cells.{u}}
  (P : Primitive S T U K M) (k : Type r) [Field k]
  {W : L → Type t} [Finite L] (D : ReadingData.{s,t,j} S L W) (h : Sufficient D.value P.coarse)

/-- 定理20.13 の粗い側の Law 値診断の入力。 -/
def coarseInput : Input D M U where
  sources := P.sources
  q := P.coarse
  surj := P.coarse_surj
  sufficient := h
  support := P.right
  mono := P.right_mono

/-- 定理20.13 の細かい側の Law 値診断。十分性は粗い reading の十分性から導出する。 -/
def fineInput : Input D K T where
  sources := P.sources
  q := P.fine
  surj := P.fine_surj
  sufficient := h.of_coarsen P.factor
  support := P.left
  mono := P.left_mono

/-- 定理20.13 の実際の比較 F。命題16.2 の比較を指定された二入力に適用する。 -/
def lawMap : (P.coarseInput D h).complex k ⟶ (P.fineInput D h).complex k :=
  (P.fineInput D h).comparison (P.coarseInput D h) k P.cells P.ρ P.factor P.compatible P.maps

/-- 定理20.13 の Law 値診断の一次比較。 -/
abbrev lawOne := (homologyMap (P.lawMap k D h) 1).hom

/-- 定理20.13 で発生ラベル a が指定する粗い側の範囲 A_a。 -/
abbrev region (a : Label D.value) := labelSet D.value P.coarse P.coarse_surj a

/-- 定理20.13 の比較 F の各成分は、命題16.2 から生成された可視セル比較になる。 -/
abbrev component (a : Label D.value) :=
  (P.fineInput D h).component (P.coarseInput D h) k P.cells P.ρ P.factor P.compatible P.maps a

/-- 定理20.13 の比較 F の各成分が支持比較の逆像と同じセルを使う。 -/
theorem fine_visible (a : Label D.value) :
    (P.fineInput D h).visible a = P.fineCells (P.ρ ⁻¹' P.region D a) := by
  rw [region, preimage_labelSet_coarsen D.value P.fine_surj P.coarse_surj h P.factor]
  rfl

/-- 定理20.13 のラベル a での同型判定は H¹(u_{A_a}) の同型判定と同値。 -/
theorem component_iff (a : Label D.value) :
    Function.Bijective (homologyMap (Three.map (P.component k D h a)) 1).hom ↔
      Function.Bijective (P.one k (P.region D a)) :=
  P.compareAt_iff k ((P.fineInput D h).maps_label (P.coarseInput D h) P.ρ P.factor a)
    (preimage_labelSet_coarsen D.value P.fine_surj P.coarse_surj h P.factor a)

end
end SHIGURE.LawSupport.Primitive
