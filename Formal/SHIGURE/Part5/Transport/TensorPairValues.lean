import Formal.SHIGURE.Part5.Transport.TensorGraph

/-!
# 定理14.2　全域で定義された部分操作と別の入力とのテンソル積

## Implementation notes

グラフをテンソル積に送った結果を、通常の線形写像のテンソル積と照合する。
原始宣言が部分操作のままでも、指定部分加群が全体ならば各入力で値が決まる。
-/

open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause

variable {k X Y Z : Type u} [CommRing k]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [Module k X] [Module k Y] [Module k Z]

/-- 定義域が全体である二つのグラフの並列合成。第二の操作は入力を保存する。 -/
theorem tensorPairs_diagonal (f : X →ₗ[k] Y) :
    Submodule.map₂ tensorPairs
      (valueGraph ⊤ (f.comp (⊤ : Submodule k X).subtype))
      (LinearMap.range ((LinearMap.id : Z →ₗ[k] Z).prod LinearMap.id)) =
    LinearMap.range (LinearMap.id.prod (TensorProduct.map f (LinearMap.id : Z →ₗ[k] Z))) := by
  apply le_antisymm
  · rw [Submodule.map₂_le]
    rintro _ ⟨x, rfl⟩ _ ⟨z, rfl⟩
    exact ⟨x.val ⊗ₜ[k] z, rfl⟩
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | tmul x z =>
      exact Submodule.apply_mem_map₂ tensorPairs
        (show (x,f x) ∈ valueGraph ⊤ (f.comp (⊤ : Submodule k X).subtype) from
          ⟨⟨x, Submodule.mem_top⟩,rfl⟩)
        (show (z,z) ∈ LinearMap.range ((LinearMap.id : Z →ₗ[k] Z).prod LinearMap.id) from ⟨z,rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- 任意の図式で恒等写像をグラフの構文として使う。 -/
def diagonal {S T : Signature.{u}} (σ : S.SortType → T.SortType) (X : TensorShape T.SortType) :
    Constraint k σ (.pair (.shape X) (.shape X)) :=
  .image (.pair (.expr (.id X)) (.expr (.id X))) (.ker (.expr (.zero X X)))

/-- 並列合成に用いる恒等グラフの評価。 -/
theorem diagonal_eval {S T : Signature.{u}} (σ : S.SortType → T.SortType)
    (X : TensorShape T.SortType) (A : TensorDomainStructure.Diagrams k T) :
    (diagonal σ X).eval A =
      LinearMap.range ((LinearMap.id : X.module A.toTensorStructure →ₗ[k] _).prod LinearMap.id) := by
  change (LinearMap.ker (0 : X.module A.toTensorStructure →ₗ[k] X.module A.toTensorStructure)).map
    (LinearMap.id.prod LinearMap.id) = _
  rw [LinearMap.ker_zero, Submodule.map_top]

end SHIGURE.Transport.TensorClause
