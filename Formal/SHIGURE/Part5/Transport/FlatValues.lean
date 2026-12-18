import Formal.SHIGURE.Part5.Transport.ValueDescent

/-!
# 第14章 §14.6　平坦変更での値写像

Implementation notes. 像への同型を包含の単射性から作り、元の値のテンソルと
像上の値との可換式を使う。代表元の選択を後続の制限や合成に持ち込まずに済む。
-/

noncomputable section
namespace SHIGURE.LinearDomain
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]
  (U : Submodule R M)

/-- 命題14.16。平坦性による包含の保存から像との標準同型を得る。 -/
def imageEquiv : (S ⊗[R] U) ≃ₗ[S] U.baseChange S :=
  LinearEquiv.ofInjective (U.subtype.baseChange S)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := S) _ U.subtype_injective)

/-- 標準同型を周囲加群で読むと包含の係数変更になる。 -/
theorem imageEquiv_apply (x : S ⊗[R] U) :
    (imageEquiv S U x).val = U.subtype.baseChange S x := rfl

/-- 命題14.16。命題14.15 の連結像は平坦変更では常に零。 -/
theorem range_domainConnecting_eq_bot : LinearMap.range (domainConnecting S U) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have h := (baseChange_subtype_eq_zero_iff S U x).mpr hx
  apply (imageEquiv S U).injective
  rw [map_zero]
  exact Subtype.ext h

/-- 命題14.16 の平坦な場合における命題14.15 の適用。 -/
theorem existsUnique_value (f : U →ₗ[R] N) :
    ∃! g : U.baseChange S →ₗ[S] S ⊗[R] N,
      ∀ x, g ((U.subtype.baseChange S).rangeRestrict x) = f.baseChange S x := by
  apply (existsUnique_value_iff S U f).mpr
  intro x hx
  rw [range_domainConnecting_eq_bot S U, Submodule.mem_bot] at hx
  rw [hx, map_zero]

end SHIGURE.LinearDomain
