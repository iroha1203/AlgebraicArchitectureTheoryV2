import Formal.SHIGURE.Part5.Transport.TreeUnit
import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples

/-!
# 構成14.6b　目標の等式によって消える生成元

## Implementation notes

第7章の定数を持つモデルに対し、一方の sort の恒等写像を零にする Law を加える。
自由構造で零でなかった葉が、目標モデルを作る際に実際に消えることを調べる。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
open SHIGURE.SemanticChanges.TensorTheory.PredicateExamples
noncomputable section
namespace SHIGURE.Transport.Multilinear.Relative.ZeroLaw

/-- 定数を保ち、定数を指定していない sort だけを零にする理論。 -/
def target : SemanticChanges.TensorTheory.Presentation ℚ where
  signature := signature
  fullDomain := theory.fullDomain
  LawName := Bool
  law b := cond b (equation (.id (.sort true)) (.zero _ _)) constantLaw

/-- 元の表示の二つの Law は目標の同じ Law によって導出する。 -/
def translation : SemanticChanges.TensorTheory.Interpretation theory target where
  onSort := id
  total f := .total f
  quantity q := nomatch q
  lawProof _ := ⟨.required false, Valid.required (P := target) false⟩

/-- 追加した等式も単一の sort への出力を持つ。 -/
theorem single : SingleOutput target := by
  intro b
  cases b
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

/-- 生成元 1 の葉は自由加群では非零。 -/
theorem before : gen translation rationalModel true (1 : ℚ) ≠ 0 :=
  (Tree.basis ℚ target.signature (leaves translation rationalModel) true).ne_zero
    (.leaf ⟨⟨true,rfl⟩,(1 : ℚ)⟩)

/-- 自由構造は目標 Law を満たさない。 -/
theorem fails : ¬ modelsProperty target ℚ (raw translation rationalModel) := by
  intro h
  exact before (LinearMap.congr_fun (h true) (gen translation rationalModel true (1 : ℚ)))

/-- 目標の Law を課した商モデルでは同じ葉の像は零になる。 -/
theorem after : image translation rationalModel true (1 : ℚ) = 0 :=
  LinearMap.congr_fun ((model translation rationalModel single).property true)
    (image translation rationalModel true (1 : ℚ))

end SHIGURE.Transport.Multilinear.Relative.ZeroLaw
