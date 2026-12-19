import Formal.SHIGURE.Part5.Diagnostics.SpecifiedBase
import Formal.SHIGURE.Part5.Diagnostics.ConeLow

/-!
# 定理16.20　通常解からの残差と写像錐への単射

## Implementation notes

定理16.20 の通常解を任意に取り、指定値との差を閉元、コホモロジー類、余核の元の順に送る。
商の代表を固定すると通常解ごとの式が見えなくなるので、余核への標準射を使う。
§16.2 の短完全列の左射で像を計算すれば、単射性が選択独立性と零性判定をともに与える。
ここまでの計算は負次数の零性を使わず、一般の整数次数複体で成り立つ。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Specified

variable {C D : CochainComplex (ModuleCat.{u} ℤ) ℤ} (F : C ⟶ D)
  (z : LinearMap.ker (C.d 1 2).hom) (b : D.X 0)
  (hb : D.d 0 1 b = F.f 1 z.val) (a₀ : C.X 0) (ha : C.d 0 1 a₀ = z.val)

/-- 定理16.20 の残差の代表。指定値の適合式と通常解の式から閉性が従う。 -/
def residualCocycle (hb : D.d 0 1 b = F.f 1 z.val) (a₀ : C.X 0)
    (ha : C.d 0 1 a₀ = z.val) : LinearMap.ker (D.d 0 1).hom :=
  ⟨b - F.f 0 a₀, by
    rw [LinearMap.mem_ker]
    change D.d 0 1 (b - F.f 0 a₀) = 0
    rw [map_sub, hb, ← ModuleCat.comp_apply, F.comm, ModuleCat.comp_apply, ha, sub_self]⟩

/-- 定理16.20 の通常解と指定値に対し、残差の代表を次数零の座標に戻す。 -/
theorem residualCocycle_val :
    (residualCocycle F z b hb a₀ ha).val = b - F.f 0 a₀ := rfl

/-- 定理16.20 の残差。適合する指定値と任意の通常解から誘導射の余核の元を作る。 -/
def residual : (cokernel (homologyMap F 0) : ModuleCat.{u} ℤ) :=
  cokernel.π (homologyMap F 0) (classOf D 0 (residualCocycle F z b hb a₀ ha))

/-- 定理16.20 の残差を具体例で計算するための式。通常解の選択を残して標準射で表す。 -/
theorem residual_eq : residual F z b hb a₀ ha =
    cokernel.π (homologyMap F 0) (classOf D 0 (residualCocycle F z b hb a₀ ha)) := rfl

/-- 定理16.20 の単射像の計算。通常解を第二成分とする対の微分が二つの代表の差になる。 -/
theorem marked_sub_inr :
    (marked F z b hb).val - (mappingCone.inr F).f 0 (residualCocycle F z b hb a₀ ha).val =
      (mappingCone F).d (-1) 0 ((Cone.prodEquiv F (-1)).symm (0, a₀)) := by
  apply (Cone.prodEquiv F 0).injective
  rw [map_sub, marked_apply, Cone.prodEquiv_inr, residualCocycle_val]
  have h := Cone.prodEquiv_d_symm F (-1) 0 (by exact a₀)
  change _ = (D.d (-1) 0 0 + F.f 0 a₀, -C.d 0 1 a₀) at h
  rw [map_zero, zero_add, ha] at h
  exact (Prod.ext (sub_sub_cancel b (F.f 0 a₀)) (sub_zero (-z.val))).trans h.symm

/-- 定理16.20 の主張。通常解から作った残差の §16.2 の単射による像は指定類に等しい。 -/
theorem low_f_residual :
    (Cone.low F 0).f (residual F z b hb a₀ ha) = obstruction F z b hb := by
  refine (ConcreteCategory.congr_hom (Cone.π_low_f F 0)
    (classOf D 0 (residualCocycle F z b hb a₀ ha))).trans ?_
  refine (homologyMap_classOf (mappingCone.inr F) 0
    (residualCocycle F z b hb a₀ ha)).trans ?_
  rw [obstruction_eq_classOf, eq_comm, ← sub_eq_zero, ← map_sub, classOf_eq_zero_iff,
    Submodule.coe_sub, mapCocycle_val]
  exact ⟨_, (marked_sub_inr F z b hb a₀ ha).symm⟩

/-- 定理16.20 の選択独立性。二つの通常解を任意に取り、§16.2 の単射で比較する。 -/
theorem residual_independent (a₁ : C.X 0) (ha₁ : C.d 0 1 a₁ = z.val) :
    residual F z b hb a₀ ha = residual F z b hb a₁ ha₁ := by
  apply (ModuleCat.mono_iff_injective (Cone.low F 0).f).mp (Cone.low_short F 0).mono_f
  rw [low_f_residual, low_f_residual]

/-- 定理16.20 の零性判定。通常解が一つあれば、残差の消滅は指定類の消滅と同値になる。 -/
theorem residual_eq_zero_iff :
    residual F z b hb a₀ ha = 0 ↔ obstruction F z b hb = 0 := by
  rw [← low_f_residual F z b hb a₀ ha]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    apply (ModuleCat.mono_iff_injective (Cone.low F 0).f).mp (Cone.low_short F 0).mono_f
    exact h.trans (map_zero _).symm

end SHIGURE.Diagnostic.Specified
