import Formal.SHIGURE.Part5.Diagnostics.Visible
import Formal.SHIGURE.Part5.Diagnostics.LawDescent
import Formal.SHIGURE.Part5.Diagnostics.Family
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定義16.1　Law 値診断複体

## Implementation notes

入力には指定した式、十分な全射とセルの支持を持たせる。値を与える Source が複数あっても各ラベルのセルの座標は部分型の元一つである。係数環は式の値域と独立に取る。
-/

open CategoryTheory
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic
variable {S L : Type u} {W : L → Type v} {T : Type w} {K : Cells.{z}}

/-- 定義16.1 の十分な reading とその支持。有限性は Source と添字のみに課す。 -/
structure Input (D : ReadingData S L W) (K : Cells.{z}) (T : Type w) where
  /-- Source の有限性。 -/
  [sources : Finite S]
  /-- 指定式の添字の有限性。 -/
  [labels : Finite L]
  /-- 指定された reading。 -/
  q : S → T
  /-- reading は全射である。 -/
  surj : Function.Surjective q
  /-- 各式の値が reading で決まる。 -/
  sufficient : Sufficient D.value q
  /-- セルごとの支持。 -/
  support : Support K T
  /-- 下位セルへの包含。 -/
  mono : support.FaceMono

namespace Input

variable {D : ReadingData S L W} (P : Input D K T) (Λ : Type r) [CommRing Λ]

/-- 定義16.1 の値が一致するセルの部分系。 -/
def visible (a : Label D.value) : Cells.{z} :=
  P.support.visible P.mono (labelSet D.value P.q P.surj a)

/-- 定義16.1 の可視性を、評価式を得た Source の存在で判定する。 -/
theorem visible_iff (a : Label D.value) (A : Set T) :
    (∃ t ∈ A, t ∈ labelSet D.value P.q P.surj a) ↔
      ∃ s, P.q s ∈ A ∧ D.value a.1 s = a.2.val :=
  exists_mem_labelSet_iff D.value P.q P.surj P.sufficient a A

/-- 定義16.1 の全ラベルの有限性。 -/
theorem finite_labels (P : Input D K T) : Finite (Label D.value) := by
  letI := P.sources
  letI := P.labels
  exact finite_label D.value

/-- 定義16.1 の Law 値診断複体。 -/
def complex : CochainComplex (ModuleCat.{max u v z r} Λ) ℤ :=
  Family.complex P.visible Λ

/-- 定義16.1 の診断コホモロジー。 -/
abbrev H (n : ℤ) := (P.complex Λ).homology n

/-- 定義16.1 の次数 0 の微分はラベルごとの端点差。 -/
theorem d_zero (x : Family.C0 P.visible Λ) (a) (e : (P.visible a).E) :
    (P.complex Λ).d 0 1 x a e =
      x a ((P.visible a).t e) - x a ((P.visible a).s e) := by
  change (Family.complex P.visible Λ).d 0 1 x a e = _
  rw [Family.complex_d_zero]
  exact (P.visible a).d0_apply Λ (x a) e

/-- 定義16.1 の次数 1 の微分はラベルごとの三辺の交代和。 -/
theorem d_one (x : Family.C1 P.visible Λ) (a) (f : (P.visible a).F) :
    (P.complex Λ).d 1 2 x a f =
      x a ((P.visible a).e01 f) - x a ((P.visible a).e02 f) + x a ((P.visible a).e12 f) := by
  change (Family.complex P.visible Λ).d 1 2 x a f = _
  rw [Family.complex_d_one]
  exact (P.visible a).d1_apply Λ (x a) f

/-- 定義16.1 の三項の外は零である。 -/
theorem outside (n : ℤ) (h₀ : n ≠ 0) (h₁ : n ≠ 1) (h₂ : n ≠ 2) :
    Limits.IsZero ((P.complex Λ).X n) :=
  Three.isZero_X _ n h₀ h₁ h₂

end Input
end SHIGURE.Diagnostic
