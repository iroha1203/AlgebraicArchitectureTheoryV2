import Formal.SHIGURE.Part5.Transport.TreeUnit
import Formal.SHIGURE.Part3.SemanticChanges.TensorPredicateExamples

/-!
# 構成14.6b　定数と sort の同一視

## Implementation notes

第7章の二つの sort の解釈で、両方の担体が一つの目標 sort に送られる。
同じ有理数モデルの引き戻しで、零の葉だけが線形性の関係により消えることを
評価の核と余単位から検査する。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
open SHIGURE.SemanticChanges.TensorTheory.PredicateExamples
noncomputable section
namespace SHIGURE.Transport.Multilinear.Relative.Example

local notation "u₀" => PredicateExamples.collapse

/-- 目標の有理数モデルを引き戻した源のモデル。 -/
abbrev source := (modelPullback u₀ ℚ).obj rationalModel

/-- 二つの名前付き Law はともに定数の単一出力を持つ。 -/
theorem single : SingleOutput theory := fun _ => ⟨false,rfl⟩

/-- 零をラベルとする葉は関係元である。 -/
theorem accepts (s : Bool) : Relation u₀ source ((u₀).onSort s) (gen u₀ source s 0) :=
  Relation.zero (i := u₀) (A := source) s

/-- 同じ sort で 1 をラベルとする葉は関係元にできない。 -/
theorem rejects (s : Bool) : ¬ Relation u₀ source ((u₀).onSort s) (gen u₀ source s (1 : ℚ)) := by
  intro h
  have z := vanishes u₀ source (B := rationalModel) (𝟙 source) _ h
  rw [LinearMap.mem_ker,eval_gen] at z
  exact (one_ne_zero : (1 : ℚ) ≠ 0) z

/-- どちらの源の sort でも、余単位でラベルを復元できる。 -/
theorem image_eq_zero_iff (s : Bool) (x : ℚ) :
    image u₀ source s x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have z := counit_apply u₀ single rationalModel s x
    rw [h,map_zero] at z
    exact z.symm
  · rintro rfl
    exact kills u₀ source (accepts s)

/-- 定数の木を商へ送り余単位を適用すると目標モデルの定数 1 が得られる。 -/
theorem constant_value :
    ((adjunction u₀ single ℚ).counit.app rationalModel).hom.onSort false
      ((project (closed u₀ source)).onSort false ((raw u₀ source).designated () rfl)) =
        (1 : ℚ) :=
  ((project (closed u₀ source)) ≫
    ((adjunction u₀ single ℚ).counit.app rationalModel).hom).preserves_designated () rfl

/-- 余単位で 1 を復元できるので、その葉は生成されたイデアルでも消えない。 -/
theorem remains (s : Bool) : image u₀ source s (1 : ℚ) ≠ 0 :=
  fun h => one_ne_zero ((image_eq_zero_iff s 1).mp h)

/-- 二つの葉のラベルが同じでも、異なる sort の生成元として区別する射。 -/
def chooseFalse : source ⟶ source := ObjectProperty.homMk {
  onSort := fun s => cond s 0 LinearMap.id
  preservesTotal := by
    intro f x
    have e : (fun j : TensorPosition (theory.signature.totalArity f).inputs =>
        (cond j.1 (0 : source.obj.carrier j.1 →ₗ[ℚ] source.obj.carrier j.1) LinearMap.id)
          (x j)) = x := by
      funext j
      exact nomatch j.2
    rw [e]
    rfl
  preservesQuantity := fun q => nomatch q }

/-- 源の sort が違う 1 の像は、同じ目標担体の中で異なる。 -/
theorem separate : image u₀ source false (1 : ℚ) ≠ image u₀ source true (1 : ℚ) := by
  intro e
  have h := congrArg ((lift u₀ source (B := rationalModel) chooseFalse single).hom.onSort false) e
  exact (one_ne_zero : (1 : ℚ) ≠ 0)
    (((lift_image u₀ source (B := rationalModel) chooseFalse single false (1 : ℚ)).symm.trans h).trans
      (lift_image u₀ source (B := rationalModel) chooseFalse single true (1 : ℚ)))

end SHIGURE.Transport.Multilinear.Relative.Example
