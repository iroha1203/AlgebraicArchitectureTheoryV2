import Formal.SHIGURE.Part5.Diagnostics.CellComparison
import Formal.SHIGURE.Part5.Diagnostics.CellMapVisibleLaws

/-!
# 命題16.2　診断複体の比較の恒等則と合成則

## Implementation notes

粗視化を合成したときの可視セルの等式から短複体の射の等式へ移る。全射の分解や可視性の証明は等式の結果に影響しない。
-/

open CategoryTheory
universe u v w y z r t
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (R : Input D N V)
  (Λ : Type r) [CommRing Λ] (m : CellMap K M) (n : CellMap M N)
  (ρ : T → U) (σ : U → V) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

/-- 命題16.2 の同じセル対応から同じ双対写像が生じる。 -/
theorem shortMap_congr {a b : CellMap K M}
    {ha : a.Compatible} {hb : b.Compatible} (e : a = b) :
    a.shortMap Λ ha = b.shortMap Λ hb := by
  cases e
  rfl

/-- 命題16.2 の恒等則。各ラベルで恒等比較を引き戻す。 -/
theorem comparison_identity :
    comparison P P Λ (CellMap.identity K) id rfl (CellMap.compatible_identity K)
      (CellMap.maps_identity P.support) = 𝟙 (P.complex Λ) := by
  rw [comparison_eq]
  refine Eq.trans ?_ (Family.map_id P.visible Λ)
  apply congrArg Family.map
  funext a
  rw [component_eq]
  refine Eq.trans ?_ (CellMap.shortMap_identity (P.visible a) Λ)
  apply shortMap_congr
  exact CellMap.visibleMap_identity P.mono _

variable (hr : R.q = σ ∘ Q.q) (hn : n.Compatible)
  (ht : n.MapsSupport σ Q.support R.support)

/-- 命題16.2 の粗視化の合成。二つの分解から合成した分解を得る。 -/
theorem coarsen_comp (h : Q.q = ρ ∘ P.q) (k : R.q = σ ∘ Q.q) :
    R.q = (σ ∘ ρ) ∘ P.q := by rw [k, h]; rfl

/-- 命題16.2 の合成則。比較の引き戻しの順序はセル対応の順序と逆になる。 -/
theorem comparison_thenMap :
    comparison P R Λ (m.thenMap n) (σ ∘ ρ) (coarsen_comp P Q R ρ σ hq hr)
      (hm.thenMap hn) (hs.thenMap ht) =
    comparison Q R Λ n σ hr hn ht ≫ comparison P Q Λ m ρ hq hm hs := by
  rw [comparison_eq, comparison_eq, comparison_eq, ← Family.map_comp]
  apply congrArg Family.map
  funext a
  rw [component_eq, component_eq, component_eq, ← CellMap.shortMap_thenMap]
  apply shortMap_congr
  exact CellMap.visibleMap_thenMap m n P.mono Q.mono R.mono hs ht
    (P.maps_label Q ρ hq a) (Q.maps_label R σ hr a)

end SHIGURE.Diagnostic.Input
