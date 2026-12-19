import Formal.SHIGURE.Part5.Diagnostics.CellMapVisible
import Formal.SHIGURE.Part5.Diagnostics.CellMapDual
import Formal.SHIGURE.Part5.Diagnostics.LawFamily
import Formal.SHIGURE.Part5.Diagnostics.FamilyMap

/-!
# 命題16.2　粗視化に付随する診断複体の比較

## Implementation notes

ラベルごとに同じ実現値を読む集合へ制限し、自由チェイン写像の双対を取る。係数環に追加条件を置かず、可視部分系の変更を出現ごとに追える形で残す。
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

/-- 命題16.2 の可視性の保存。粗視化の前後で同じ式を読む。 -/
theorem maps_label (h : Q.q = ρ ∘ P.q) (a : Label D.value) :
    Set.MapsTo ρ (labelSet D.value P.q P.surj a) (labelSet D.value Q.q Q.surj a) := by
  intro t ht
  rw [← preimage_labelSet_coarsen D.value P.surj Q.surj Q.sufficient h a] at ht
  exact ht

/-- 命題16.2 の各ラベルに対する可視セルの像。 -/
def labelMap (a : Label D.value) : CellMap (P.visible a) (Q.visible a) :=
  m.visibleMap P.mono Q.mono hs (P.maps_label Q ρ hq a)

/-- 命題16.2 の射影。ラベル制限は支持と対象集合による可視制限である。 -/
theorem labelMap_eq (a : Label D.value) :
    labelMap P Q m ρ hq hs a = m.visibleMap P.mono Q.mono hs (P.maps_label Q ρ hq a) := rfl

/-- 命題16.2 の可視セルの像は整数の面条件も満たす。 -/
theorem labelMap_compatible (h : m.Compatible) (a : Label D.value) :
    (labelMap P Q m ρ hq hs a).Compatible :=
  h.visibleMap P.mono Q.mono hs (P.maps_label Q ρ hq a)

/-- 命題16.2 のラベルごとの短複体の射。 -/
def component (a : Label D.value) : (Q.visible a).short Λ ⟶ (P.visible a).short Λ :=
  (labelMap P Q m ρ hq hs a).shortMap Λ (labelMap_compatible P Q m ρ hq hs hm a)

/-- 命題16.2 の成分を可視なセル対応の双対で計算する。 -/
theorem component_eq (a : Label D.value) :
    component P Q Λ m ρ hq hm hs a =
      (labelMap P Q m ρ hq hs a).shortMap Λ (labelMap_compatible P Q m ρ hq hs hm a) := rfl

/-- 命題16.2 のコチェイン写像。粗から細へ引き戻す。 -/
def comparison : Q.complex Λ ⟶ P.complex Λ :=
  Family.map (component P Q Λ m ρ hq hm hs)

/-- 命題16.2 のコチェイン写像はラベルごとの射をまとめたもの。 -/
theorem comparison_eq :
    comparison P Q Λ m ρ hq hm hs = Family.map (component P Q Λ m ρ hq hm hs) := rfl

end SHIGURE.Diagnostic.Input
