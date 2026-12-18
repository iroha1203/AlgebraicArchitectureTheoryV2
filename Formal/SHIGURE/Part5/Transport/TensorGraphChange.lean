import Formal.SHIGURE.Part5.Transport.TensorGraph

/-!
# 定理14.2　部分操作のグラフと係数変更

## Implementation notes

グラフを入力と出力の対の像として表し、右完全性で像を移す。
入力側の包含の単射性は、代表を忘れた後で出力を読む箇所に限って使う。
交差や核と係数変更の交換性は原始グラフの計算には不要である。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure

variable {k : Type u} [CommRing k] (R : Type u) [CommRing R] [Algebra k R]
  {K : Type u} (M : K → ModuleCat.{u} k) (Γ : List K)
  {N : Type u} [AddCommGroup N] [Module k N]

/-- 変更後に指定した部分加群は元の部分加群の像である。 -/
theorem change_submodule (D : Submodule k (InputTensor k M Γ)) :
    (D.baseChange R).map (inputTensorBaseChange k M R Γ).toLinearMap =
      extendedDomain R (M := M) (Γ := Γ) D.subtype := by
  unfold extendedDomain extendDomainMap
  rw [LinearMap.range_comp]
  rfl

/-- グラフの比較に使う直積の同型。 -/
def graphChange (N : Type u) [AddCommGroup N] [Module k N] :
    (R ⊗[k] (InputTensor k M Γ × N)) ≃ₗ[R]
      (InputTensor R (extendCarriers k M R) Γ × (R ⊗[k] N)) :=
  (TensorProduct.prodRight k R R _ _).trans
    ((inputTensorBaseChange k M R Γ).prodCongr (LinearEquiv.refl R _))

/-- グラフの入力と値をまとめた写像の比較。 -/
theorem change_pair (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] N) :
    (graphChange R M Γ N).toLinearMap.comp ((D.subtype.prod v).baseChange R) =
      (extendDomainMap R (M := M) (Γ := Γ) D.subtype).prod (v.baseChange R) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  rfl

/-- 定理14.2 で入力テンソルの係数比較を行った後の値グラフの一致。 -/
theorem change_graph (D : Submodule k (InputTensor k M Γ)) (v : D →ₗ[k] N)
    (h : Function.Injective (D.subtype.baseChange R)) :
    ((valueGraph D v).baseChange R).map (graphChange R M Γ N).toLinearMap =
      valueGraph _ (tensorPartialAt R (M := M) (Γ := Γ) D v h) := by
  rw [valueGraph, ← LinearDomain.range_baseChange, ← LinearMap.range_comp, change_pair]
  ext ⟨x,y⟩
  rw [mem_graph]
  constructor
  · rintro ⟨z,hz⟩
    have e : extendDomainMap R (M := M) (Γ := Γ) D.subtype z = x := congrArg Prod.fst hz
    exact ⟨⟨z,e⟩, (tensorPartialAt_apply D v h _ z e).trans (congrArg Prod.snd hz)⟩
  · rintro ⟨hx,rfl⟩
    obtain ⟨z,hz⟩ := hx
    exact ⟨z, Prod.ext hz (tensorPartialAt_apply D v h _ z hz).symm⟩

end SHIGURE.Transport.TensorClause
