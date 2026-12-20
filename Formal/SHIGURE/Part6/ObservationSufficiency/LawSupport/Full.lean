import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Period

/-!
# 定理20.14　全支持の一次コホモロジーと安全性の失敗

## Implementation notes

定義16.1 のコホモロジーへの射影と周期の核を比較する。
次元の一致だけでは例20.15 の連結射の値を指定できないため、
同値を辺関数の代表で正規化しておく。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 定理20.14 の全支持での閉路の一次コホモロジー。 -/
abbrev H1 := ((full k).cochains Λ).homology 1

/-- 定理20.14 の細側の閉路では全辺関数が閉元。 -/
def cocycle :
    ((full k).E → Λ) →ₗ[Λ] LinearMap.ker (((full k).cochains Λ).d 1 (1 + 1)).hom where
  toFun z := ⟨z, by
    rw [LinearMap.mem_ker]
    change (((full k).cochains Λ).d 1 2).hom z = 0
    rw [Cells.cochains_d_one]
    exact funext fun f => Empty.elim f.val⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- 定理20.14 の閉路の辺関数が表す類。 -/
def edgeClass : ((full k).E → Λ) →ₗ[Λ] H1 k Λ :=
  (classOf _ 1).comp (cocycle k Λ)

/-- 閉路の全支持の各類は辺関数で表される。 -/
theorem class_surjective : Function.Surjective (edgeClass k Λ) := by
  intro y
  obtain ⟨z, rfl⟩ := classOf_surjective _ 1 y
  exact ⟨z.val, rfl⟩

/-- 閉路の全支持では一次の類が消えることと周期が零であることが一致。 -/
theorem ker_edgeClass : (edgeClass k Λ).ker = (per k Λ).ker := by
  ext z
  rw [LinearMap.mem_ker, edgeClass, LinearMap.comp_apply, classOf_eq_zero_iff, LinearMap.mem_ker,
    per_zero]
  change z ∈ LinearMap.range (((full k).cochains Λ).d 0 1).hom ↔ _
  rw [Cells.cochains_d_zero]
  rfl

/-- 定理20.14 の全支持の閉路側 H¹ と係数体の線形同値。 -/
def periodEquiv : H1 k Λ ≃ₗ[Λ] Λ :=
  ((edgeClass k Λ).quotKerEquivOfSurjective (class_surjective k Λ)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_edgeClass k Λ) ≪≫ₗ
    (per k Λ).quotKerEquivOfSurjective (fun c => ⟨pulse k Λ c, per_pulse k Λ c⟩)

/-- 定理20.14 の同値は辺関数で表された類にその周期を対応させる。 -/
theorem period_class (z : (full k).E → Λ) :
    periodEquiv k Λ (edgeClass k Λ z) = per k Λ z := by
  simp only [periodEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- 定理20.14・例20.15 の a₀ のみで値 1 を取る類は非零。 -/
theorem pulse_ne : edgeClass k Λ (pulse k Λ 1) ≠ 0 := by
  intro h
  have e := congrArg (periodEquiv k Λ) h
  rw [period_class, per_pulse, map_zero] at e
  exact one_ne_zero e

/-- 例20.15 の一点支持の類は全支持の H¹ を生成する。 -/
theorem generated (y : H1 k Λ) :
    y = periodEquiv k Λ y • edgeClass k Λ (pulse k Λ 1) := by
  apply (periodEquiv k Λ).injective
  rw [map_smul, period_class, per_pulse, smul_eq_mul, mul_one]

/-- 定理20.14 の閉路側の全支持での比較は全射でない。 -/
theorem not_surjective : ¬ Function.Surjective ((system k true).one Λ Set.univ) := by
  intro h
  obtain ⟨x, hx⟩ := h (edgeClass k Λ (pulse k Λ 1))
  apply pulse_ne k Λ
  exact hx.symm.trans ((congrArg _ ((coarse_zero (k := k) Set.univ Λ).elim x 0)).trans
    (map_zero _))

/-- 定理20.14 の閉路側は安全性を満たさない。 -/
theorem cycle_unsafe : ¬ (system k true).Safe Λ :=
  fun h => not_surjective k Λ (h Set.univ).2

end
end SHIGURE.LawSupport.Cycle
