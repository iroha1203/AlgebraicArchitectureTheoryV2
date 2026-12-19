import Formal.SHIGURE.Part5.Diagnostics.DefectSix

/-!
# 例16.4　二段階の比較と欠損の零性

## Implementation notes

第16章 §16.2 の比較写像をそのまま合成できるよう、線形同型の条件は
`Function.Bijective` で表す。逆写像の選択は不要で、必要なら
`LinearEquiv.ofBijective` で線形同型を得られる。全単射の合成則は次元に依存しない。
有限次元性は核と余核について、次元が零ならば自明であることを示す際に使う。
-/

namespace SHIGURE.Diagnostic.Defect

variable {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  (f : A →ₗ[K] B) (g : B →ₗ[K] C)

/-- 例16.4 の一般則。本文の二つの線形比較とその合成のうち、任意の二射が
同型なら残る一射も同型となる。 -/
theorem bijective_two_out_of_three :
    (Function.Bijective f → Function.Bijective g → Function.Bijective (g.comp f)) ∧
    (Function.Bijective f → Function.Bijective (g.comp f) → Function.Bijective g) ∧
    (Function.Bijective g → Function.Bijective (g.comp f) → Function.Bijective f) :=
  ⟨fun hf hg => hg.comp hf,
    fun hf => (Function.Bijective.of_comp_iff g hf).mp,
    fun hg => (Function.Bijective.of_comp_iff' hg f).mp⟩

/-- 例16.4 の欠損判定に用いる `defect` の特徴づけ。§16.2 の体係数と
始域・終域の有限次元性から、核と余核の自明性を次元で判定する。 -/
theorem defect_eq_zero_iff_bijective [FiniteDimensional K A] [FiniteDimensional K B] :
    defect f = (0, 0) ↔ Function.Bijective f := by
  rw [defect, Prod.mk.injEq, Module.finrank_eq_zero_iff_of_free,
    Module.finrank_eq_zero_iff_of_free, Submodule.subsingleton_iff_eq_bot,
    Submodule.Quotient.subsingleton_iff, LinearMap.ker_eq_bot, LinearMap.range_eq_top]
  rfl

/-- 例16.4 の一般則を §16.2 の有限次元の体係数の下で欠損に適用する。
前段・後段・合成のうち二つの欠損が零なら残る欠損も零となる。 -/
theorem defect_zero_two_out_of_three [FiniteDimensional K A] [FiniteDimensional K B]
    [FiniteDimensional K C] :
    (defect f = (0, 0) → defect g = (0, 0) → defect (g.comp f) = (0, 0)) ∧
    (defect f = (0, 0) → defect (g.comp f) = (0, 0) → defect g = (0, 0)) ∧
    (defect g = (0, 0) → defect (g.comp f) = (0, 0) → defect f = (0, 0)) := by
  simp only [defect_eq_zero_iff_bijective]
  exact bijective_two_out_of_three f g

end SHIGURE.Diagnostic.Defect
