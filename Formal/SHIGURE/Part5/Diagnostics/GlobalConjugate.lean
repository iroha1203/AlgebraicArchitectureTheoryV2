import Formal.SHIGURE.Part5.Diagnostics.GlobalRow

/-!
# 定理16.25　一次比較の同型による欠損の保存

## Implementation notes

定理16.3 の `Defect.defect` の二成分を、始域の同型を核に制限し、終域の同型を
像による商に降ろして比較する。階数からの引き算を使わず、有限次元性を要しない。
-/

namespace SHIGURE.Diagnostic.Gluing.Global

variable {k A B C D : Type*} [Field k]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]

/-- 定理16.25 の Law 値成分への適用を支える `Defect.defect` の補題。
§16.9 の体上の一次比較を単一ラベルとセル系で表したものが `f, g` である。
始域と終域の同型 `d, e` は `unitIso` から、可換性 `h` は `cellComparison_comm`
から、それぞれ一次コホモロジーを取って得る。 -/
theorem defect_congr (f : A →ₗ[k] B) (g : C →ₗ[k] D)
    (d : A ≃ₗ[k] C) (e : B ≃ₗ[k] D) (h : ∀ x, e (f x) = g (d x)) :
    Defect.defect f = Defect.defect g := by
  have hk : f.ker.map d.toLinearMap = g.ker := by
    ext x
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
      ← e.map_eq_zero_iff, h, d.apply_symm_apply]
  have hr : f.range.map e.toLinearMap = g.range := by
    have hc : e.toLinearMap.comp f = g.comp d.toLinearMap := LinearMap.ext h
    rw [← LinearMap.range_comp, hc, LinearEquiv.range_comp]
  exact Prod.ext (d.ofSubmodules _ _ hk).finrank_eq
    (Submodule.Quotient.equiv _ _ e hr).finrank_eq

end SHIGURE.Diagnostic.Gluing.Global
