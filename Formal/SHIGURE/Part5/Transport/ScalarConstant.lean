import Formal.SHIGURE.Part5.Transport.ScalarRestriction
import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples

/-!
# 補題14.6a　定数操作と出力条件の検査

## Implementation notes

第7章の二つの sort と定数 1 を持つ有理数モデルを使う。
同じ署名と担体に対し、単一出力と二つの出力の差を Law の型で検査する。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
open SHIGURE.SemanticChanges.TensorTheory.PredicateExamples
noncomputable section
namespace SHIGURE.Transport.Multilinear.Constant

/-- 書かれた係数を整数とし、同じ定数操作の二つの等式を読む。 -/
def integers : SemanticChanges.TensorTheory.Presentation ℤ where
  signature := signature
  fullDomain := theory.fullDomain
  LawName := Bool
  law _ := equation (.total ()) (.total ())

/-- 定数の等式は可変 sort 一つに出力する。 -/
theorem allowed : SingleOutput integers := fun _ => ⟨false,rfl⟩

/-- 有理数の同じモデルを整数係数の表示で読む。 -/
def original : Models integers ℚ := ⟨rationalModel.obj,fun _ => rfl⟩

/-- 制限後も整加群で指定された有理数は 1 のままである。 -/
def restricted : Models integers ℤ := ⟨restrict ℤ original.obj,fun _ => rfl⟩

/-- 制限した構造の定数は零と区別できる。 -/
theorem designated :
    restricted.obj.designated () rfl = (1 : ℚ) ∧
    restricted.obj.designated () rfl ≠ (0 : ℚ) := rationalModel_designates_one

/-- 同じ署名で一つの sort の二乗テンソル上に交換則を課す。 -/
def exchanged (k : Type) [CommRing k] : SemanticChanges.TensorTheory.Presentation k where
  signature := signature
  fullDomain := theory.fullDomain
  LawName := Unit
  law _ := equation (.swap (.sort false) (.sort false)) (.id _)

/-- 同じ sort を二回出力する式は単一出力の条件に入らない。 -/
theorem excluded (k : Type) [CommRing k] : ¬ SingleOutput (exchanged k) := by
  intro h
  obtain ⟨s,e⟩ := h ()
  cases e

/-- 整数から有理数への係数変更。 -/
def rational : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ ℚ :=
  CommAlgCat.ofHom (Algebra.ofId ℤ ℚ)

/-- 制限した定数モデルは、混合比較の入力として第7章の交換に渡せる。 -/
theorem exchange (i : SemanticChanges.TensorTheory.Interpretation integers integers) :
    (modelPullback i ℤ ⋙ coefficientChange integers rational).obj restricted =
      (coefficientChange integers rational ⋙ modelPullback i ℚ).obj restricted :=
  Functor.congr_obj (model_coefficient_square i rational) restricted

end SHIGURE.Transport.Multilinear.Constant
