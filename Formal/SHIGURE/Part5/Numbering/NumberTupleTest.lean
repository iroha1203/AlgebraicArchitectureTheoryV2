import Formal.SHIGURE.Part5.Numbering.NumberTuple

/-!
# 命題D.9・定理16.32　一枚の被覆での番号付けの正負例

## Implementation notes

恒等被覆は一つの根を持つ。同じ被覆で一つの番号を指定する場合と、
二つの異なる番号を付けようとする場合を比較する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)

/-- 命題D.9 の恒等被覆では一根にちょうど一つの番号を振ることができ、
二つの異なる番号を振ることはできない。 -/
theorem tuple_test :
    (∃ w : Fiber x (forget (𝟙 U) 1), (entries (𝟙 U) 1 x w 0).val = x) ∧
      IsEmpty (Fiber x (forget (𝟙 U) 2)) := by
  let v : Fin 1 → Fiber x (𝟙 U) := fun _ => ⟨x, Category.comp_id _⟩
  have hv : Function.Injective v := Function.injective_of_subsingleton _
  refine ⟨⟨tuple _ _ _ hv, ?_⟩, ⟨fun w => ?_⟩⟩
  · exact congrArg Subtype.val (entries_tuple (𝟙 U) 1 x hv 0)
  · have e (i : Fin 2) : (entries (𝟙 U) 2 x w i).val = x :=
      (Category.comp_id _).symm.trans (entries (𝟙 U) 2 x w i).property
    exact zero_ne_one (entries_injective (𝟙 U) 2 x w (Subtype.ext ((e 0).trans (e 1).symm)))

end SHIGURE.Diagnostic.Numbering
