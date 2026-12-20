import Formal.SHIGURE.Part5.Numbering.NumberMonodromy
import Formal.SHIGURE.Part5.Numbering.NumberTest

/-!
# 命題D.9・定理16.32　全単射での一根と空の根集合

## Implementation notes

指定列挙の存在は有限性から構成し、同じ連結基底の恒等射と空被覆を比較する。
根が空でも番号付けが存在するので、固定点を持つことと番号を振れることの違いを検査できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U : Scheme.{u}} [ConnectedSpace U] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U)

/-- 命題D.9 の評価の全単射と固定点判定の例。恒等被覆は切断に対応する固定点を持つが、
空の有限 étale 射の群作用は固定点を持たない。 -/
theorem fixed_test :
    (∃ y : Fiber x (𝟙 U), ∀ γ : group (𝟙 U) _ x (enumerate (𝟙 U) x),
      monodromy (𝟙 U) _ x (enumerate (𝟙 U) x) γ y = y) ∧
    ¬ (∃ y : Fiber x (Scheme.emptyTo U),
      ∀ γ : group (Scheme.emptyTo U) _ x (enumerate (Scheme.emptyTo U) x),
        monodromy (Scheme.emptyTo U) _ x (enumerate (Scheme.emptyTo U) x) γ y = y) := by
  rw [← nonempty_section_iff, ← nonempty_section_iff]
  exact ⟨⟨(identity_test x).choose⟩, (empty_test x).2.2.2⟩

end SHIGURE.Diagnostic.Numbering
