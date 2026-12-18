import Formal.SHIGURE.Part5.Transport.DomainTests
import Formal.SHIGURE.Part5.Transport.TensorDomains

/-!
# 定理14.2　翻訳した部分操作を入力テンソル上で比較する

## Implementation notes

翻訳に現れた交差と核の交換性は解部分加群に使い、指定された包含の
単射性は値の一意性に使う。定義域上だけで与えられた線形写像を、入力
加群全体に延長する仮定は要らない。
-/

universe u
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace SHIGURE.Transport
open TensorRealization

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {K : Type u} (M : K → ModuleCat.{u} R) (Γ : List K)
  (p : LinearDomain.Formula (ModuleCat.of R (InputTensor R M Γ)))

/-- 変更した式から関係を再計算した結果を、元の関係のテンソル像と同定する。 -/
theorem tensor_locus (h : p.Compatible S) :
    extendedDomain S (M := M) (Γ := Γ) p.solutions.subtype =
      (p.extended S).map (inputTensorBaseChange R M S Γ).toLinearMap := by
  rw [← p.compare_solutions S h]
  unfold extendedDomain extendDomainMap
  rw [LinearMap.range_comp]
  rfl

/-- 再計算した式の解と、元の定義域のテンソルを線形同型で結ぶ。 -/
def tensor_locus_equiv (h : p.Compatible S)
    (mono : Function.Injective (p.solutions.subtype.baseChange S)) :
    (S ⊗[R] p.solutions) ≃ₗ[S]
      (p.extended S).map (inputTensorBaseChange R M S Γ).toLinearMap :=
  (LinearEquiv.ofInjective (extendDomainMap S (M := M) (Γ := Γ) p.solutions.subtype)
    ((inputTensorBaseChange R M S Γ).injective.comp mono)).trans
    (LinearEquiv.ofEq _ _ (tensor_locus S M Γ p h))

/-- 翻訳した式の解を担う入力で、両方向に部分操作の値グラフを読み出せる。 -/
theorem tensor_locus_graph (h : p.Compatible S)
    (mono : Function.Injective (p.solutions.subtype.baseChange S))
    {N : Type u} [AddCommGroup N] [Module R N] (v : p.solutions →ₗ[R] N)
    (x : InputTensor S (extendCarriers R M S) Γ) (y : S ⊗[R] N) :
    (∃ hx : x ∈ extendedDomain S (M := M) (Γ := Γ) p.solutions.subtype,
      tensorPartialAt S (M := M) (Γ := Γ) p.solutions v mono ⟨x, hx⟩ = y) ↔
    (∃ hx : x ∈ (p.extended S).map (inputTensorBaseChange R M S Γ).toLinearMap,
      v.baseChange S ((tensor_locus_equiv S M Γ p h mono).symm ⟨x, hx⟩) = y) := by
  let e := tensor_locus_equiv S M Γ p h mono
  have mem := SetLike.ext_iff.mp (tensor_locus S M Γ p h) x
  have value (hx : x ∈ extendedDomain S (M := M) (Γ := Γ) p.solutions.subtype)
      (gx : x ∈ (p.extended S).map (inputTensorBaseChange R M S Γ).toLinearMap) :
      tensorPartialAt S (M := M) (Γ := Γ) p.solutions v mono ⟨x, hx⟩ =
        v.baseChange S (e.symm ⟨x, gx⟩) := by
    apply tensorPartialAt_apply
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, gx⟩)
  constructor
  · rintro ⟨hx, hv⟩
    exact ⟨mem.mp hx, (value hx (mem.mp hx)).symm.trans hv⟩
  · rintro ⟨gx, hv⟩
    exact ⟨mem.mpr gx, (value (mem.mpr gx) gx).trans hv⟩

end SHIGURE.Transport
