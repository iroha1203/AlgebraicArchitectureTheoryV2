import Formal.SHIGURE.Part5.Transport.TensorDomains

/-!
# 定理14.2　部分操作のテンソル積

## Implementation notes

二つのグラフの入出力をそれぞれテンソル積に送り、純テンソルで生成される
部分加群を取る。一般の加群ではテンソル積を取ると入力の包含が単射とは
限らない。ここでは関係の像を取り、値の一意性は翻訳の最終段で検査する。
-/

open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause

variable {k : Type u} [CommRing k]
  {X Y Z W : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
  [Module k X] [Module k Y] [Module k Z] [Module k W]

/-- 二組の入出力から、並列に作用する二つの部分操作の入出力を得る。 -/
def tensorPairs : (X × Y) →ₗ[k] (Z × W) →ₗ[k] (X ⊗[k] Z) × (Y ⊗[k] W) :=
  LinearMap.mk₂ k (fun a b => (a.1 ⊗ₜ[k] b.1, a.2 ⊗ₜ[k] b.2))
    (by intros; simp [TensorProduct.add_tmul])
    (by intros; simp [TensorProduct.smul_tmul'])
    (by intros; simp [TensorProduct.tmul_add])
    (by intros; simp [TensorProduct.tmul_smul])

variable {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P] {R : Type u} [CommRing R] [Algebra k R]
  {U V H : Type u} [AddCommGroup U] [AddCommGroup V] [AddCommGroup H]
  [Module R U] [Module R V] [Module R H]

/-- 双線形写像の像を取る操作は、係数変更後に両因子の像を取る操作と交換する。 -/
theorem map_baseChange_bilinear (f : M →ₗ[k] N →ₗ[k] P) (g : U →ₗ[R] V →ₗ[R] H)
    (a : R ⊗[k] M ≃ₗ[R] U) (b : R ⊗[k] N ≃ₗ[R] V) (c : R ⊗[k] P ≃ₗ[R] H)
    (hf : ∀ x y, c (1 ⊗ₜ[k] f x y) = g (a (1 ⊗ₜ[k] x)) (b (1 ⊗ₜ[k] y)))
    (D : Submodule k M) (E : Submodule k N) :
    ((Submodule.map₂ f D E).baseChange R).map c.toLinearMap =
      Submodule.map₂ g ((D.baseChange R).map a.toLinearMap) ((E.baseChange R).map b.toLinearMap) := by
  rw [Submodule.map₂_eq_span_image2, Submodule.baseChange_span, Submodule.map_span,
    Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span,
    Submodule.map_span, Submodule.map₂_span_span]
  apply congrArg (Submodule.span R)
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, (hf x y).symm⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩, hf x y⟩

end SHIGURE.Transport.TensorClause
