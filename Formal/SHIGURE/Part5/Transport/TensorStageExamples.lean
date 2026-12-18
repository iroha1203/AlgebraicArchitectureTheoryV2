import Formal.SHIGURE.Part5.Transport.TensorStage
import Formal.SHIGURE.Part5.Transport.TensorConstraintExamples
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-!
# 定理14.2　固定された翻訳の許容性

## Implementation notes

部分操作は実際の一変数のグラフを逆像で読み、関係は 2 倍写像の核を経由して
指定する。同じ整数モデルと翻訳で、環射ごとに核の条件が変わることを確認する。
-/

open CategoryTheory
open scoped nonZeroDivisors
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

/-- 一変数の署名に対する恒等な名前対応。 -/
abbrev unaryNames : SemanticChanges.TensorTheory.Substitution ℤ unary unary :=
  .ofNames (SignatureNames.identity _)

/-- 部分操作の原始グラフを読み、関係ではテンソル単位の 2 倍写像の核を用いる。 -/
def integerTranslation : Translation unaryNames where
  rel _ := .preimage (.comp (.expr (.zero _ .unit)) (.rename _))
    (.ker (.smul 2 (.expr (.id .unit))))
  graph p := .preimage (.pair (.comp (.rename _) (.fst _ _)) (.snd _ _)) (.graph p)

/-- どの整数倍でも、引き戻したグラフに同じ入力で複数の値は現れない。 -/
theorem integer_unique (n : ℤ) (p : unary.Partial) :
    Function.Injective (project ((integerTranslation.graph p).eval (integerModel n))) := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ (e : x = x')
  subst x'
  let A := integerModel n
  let z := renamedArgumentsEquiv (S := unary) A.toTensorStructure unaryNames.onSort
    (unary.partialArity p).inputs x
  have a : (z,y) ∈ valueGraph (A.dom p) (A.partialValue p) := h
  have b : (z,y') ∈ valueGraph (A.dom p) (A.partialValue p) := h'
  obtain ⟨_,rfl⟩ := (mem_graph _ _ _ _).mp a
  obtain ⟨_,rfl⟩ := (mem_graph _ _ _ _).mp b
  rfl

/-- 同じ図式と翻訳で有理化は許され、二元体への係数変更は核の検査に失敗する。 -/
theorem stage_example :
    Stage integerTranslation (integerModel 1) ℚ ∧
      ¬ Stage integerTranslation (integerModel 1) (ZMod 2) := by
  letI : Module.Flat ℤ ℚ := IsLocalization.flat ℚ ℤ⁰
  refine ⟨Stage.of_flat _ _, fun h => ?_⟩
  exact kernel_example.2.2 (h.relation ()).1

end SHIGURE.Transport.TensorClause
