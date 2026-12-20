import Formal.SHIGURE.Part5.Numbering.NumberLabel
import Formal.SHIGURE.Part5.Numbering.NumberAbove
import Formal.SHIGURE.Part5.Geometry.EtaleCompare

/-!
# 命題D.9・定理16.32　重なり上で根を読む射

## Implementation notes

番号付けの連結成分と任意の試験スキームの積に、成分の安定化群を作用させる。
補題D.6 の標準比較と分裂切断の合成を二つの射影で比較し、幾何点だけでなく
各試験スキーム上での自明化の変化を扱えるようにする。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q) [ConnectedSpace U]

local notation "w₀" => based q n x e
local notation "p₀" => componentMap x (forget q n) w₀
open SHIGURE.SmallEtale Opposite
variable (T : U.Etale)

/-- 命題D.9 の番号付けの成分の遷移を、試験スキームに沿って引き戻したもの。 -/
def deckAbove (γ : group q n x e) : above p₀ T ⟶ above p₀ T :=
  (change_isPullback p₀ T).lift (changeFst p₀ T)
    ((overBase ((change p₀).obj T)).hom ≫ deck q n x w₀ γ)
    (by rw [Category.assoc, deck_comp, (change_isPullback p₀ T).w])

/-- 命題D.9 の遷移は試験スキームへの射影を保つ。 -/
theorem deckAbove_fst (γ : group q n x e) :
    deckAbove q n x e T γ ≫ changeFst p₀ T = changeFst p₀ T :=
  (change_isPullback p₀ T).lift_fst _ _ _

/-- 命題D.9 の遷移の番号付け成分への射影は元の置換を与える。 -/
theorem deckAbove_snd (γ : group q n x e) :
    deckAbove q n x e T γ ≫ (overBase ((change p₀).obj T)).hom =
      (overBase ((change p₀).obj T)).hom ≫ deck q n x w₀ γ :=
  (change_isPullback p₀ T).lift_snd _ _ _

/-- 命題D.9 の一つの根の読み取り。分裂切断に補題D.6 の比較射を合成する。 -/
def chart (y : Fiber x q) : above p₀ T ⟶ above q T :=
  aboveSection _ (sheet q n x e y) (sheet_fst q n x e y) ((change p₀).obj T) ≫
    compareAbove (IsPullback.of_hasPullback p₀ q).flip T

/-- 命題D.9 の読み取りの試験スキームへの射影。 -/
theorem chart_fst (y : Fiber x q) :
    chart q n x e T y ≫ changeFst q T = changeFst p₀ T := by
  rw [chart, Category.assoc, compareAbove_fst, ← Category.assoc, aboveSection_fst, Category.id_comp]

/-- 命題D.9 の読み取りの根への射影。 -/
theorem chart_snd (y : Fiber x q) :
    chart q n x e T y ≫ (overBase ((change q).obj T)).hom =
      (overBase ((change p₀).obj T)).hom ≫ label q n x e y := by
  rw [chart, Category.assoc, compareAbove_snd, ← Category.assoc, aboveSection_snd,
    Category.assoc, sheet_snd]

/-- 命題D.9 の根を読む射の遷移。成分の自己積を覆う各グラフで成立する。 -/
theorem deckAbove_chart (γ : group q n x e) (y : Fiber x q) :
    deckAbove q n x e T γ ≫ chart q n x e T y =
      chart q n x e T (monodromy q n x e γ y) := by
  apply (change_isPullback q T).hom_ext
  · rw [Category.assoc, chart_fst, deckAbove_fst, chart_fst]
  · rw [Category.assoc, chart_snd, ← Category.assoc, deckAbove_snd, Category.assoc,
      deck_label, chart_snd]
    rfl

end SHIGURE.Diagnostic.Numbering
