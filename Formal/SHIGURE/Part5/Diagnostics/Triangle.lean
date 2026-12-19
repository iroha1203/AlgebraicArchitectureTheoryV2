import Formal.SHIGURE.Part5.Diagnostics.LawFamily
import Formal.SHIGURE.Part2.Quantities.InverseExample
import Formal.SHIGURE.Part1.ContextExamples

/-!
# 構成16.2a　必須残差が零の面なし三角形

## Implementation notes

第5章の逆元のモデルで必須残差を読み出す。残差の値域は整数、診断係数環は独立である。面を置かず辺の順を 01、12、20 として三点の循環加算で表す。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Triangle

open Quantities Chapter3.OmittedLaw

/-- 構成16.2a の面なし三角形で読む第5章の逆元条件。 -/
abbrev presentation := inversePresentation ℤ constants

/-- 構成16.2a の必須条件を満たす第5章のモデル。 -/
def model : presentation.Model ℤ := inverseModel ℤ constants (1 : ℤˣ)

/-- 構成16.2a のモデルの全ての必須残差が零である。 -/
theorem residual_zero (l : presentation.Law) (x : presentation.Input l) :
    presentation.evaluate model.val (presentation.residual l x) = 0 := by
  rw [presentation.evaluate_residual, model.property l x, sub_self]

/-- 構成16.2a の読み出し式は実際に与えた入力で必須残差を評価する。 -/
def data : ReadingData PUnit.{1} PUnit.{1} (fun _ => ℤ) where
  Expr l := PUnit.{1} → presentation.Input l
  expr _ := id
  eval l f x := presentation.evaluate model.val (presentation.residual l (f x))

/-- 構成16.2a の単一のラベルを与える残差。 -/
theorem value_zero (l x : PUnit.{1}) : data.value l x = 0 := residual_zero l x

/-- 構成16.2a の面を持たない三点のセル系。 -/
def cells : Cells where
  V := Fin 3
  E := Fin 3
  F := Empty
  s := id
  t i := i + 1
  e01 := Empty.elim
  e02 := Empty.elim
  e12 := Empty.elim
  v0 f := f.elim
  v1 f := f.elim
  v2 f := f.elim

/-- 構成16.2a の各頂点を唯一の入力が支える例。 -/
def input : Input data cells PUnit.{1} where
  q := id
  surj := Function.surjective_id
  sufficient _ _ _ h := congrArg _ h
  support := Support.generated cells (fun _ => Set.univ)
  mono := Support.generated_mono _

/-- 構成16.2a の唯一のラベルは必須残差の値 0 に対応する。 -/
def label : Label data.value := ⟨PUnit.unit, 0, PUnit.unit, value_zero _ _⟩

/-- 構成16.2a のラベルは実現値しか含まないため一意。 -/
theorem label_eq (a : Label data.value) : a = label := by
  obtain ⟨⟨⟩,w,x,rfl⟩ := a
  exact congrArg (Sigma.mk PUnit.unit) (Subtype.ext (value_zero _ x))

/-- 構成16.2a の三頂点はいずれも可視。 -/
def vertex (a : Label data.value) (i : Fin 3) : (input.visible a).V :=
  ⟨i, PUnit.unit, Set.mem_univ _, by rw [label_eq a]; exact value_zero _ _⟩

/-- 構成16.2a の三辺はいずれも可視。 -/
def edge (a : Label data.value) (i : Fin 3) : (input.visible a).E :=
  ⟨i, PUnit.unit, ⟨Set.mem_univ _, Set.mem_univ _⟩, by rw [label_eq a]; exact value_zero _ _⟩

end SHIGURE.Diagnostic.Triangle
