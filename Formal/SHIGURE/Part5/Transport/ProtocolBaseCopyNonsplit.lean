import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopySplit
import Formal.SHIGURE.Part5.Transport.ProtocolBaseLoop
import Mathlib.Data.Complex.Basic

/-!
# 構成14.10b　実スペクトル上の非分裂な観測付き図式

## Implementation notes

複素スペクトルの表現層を自身へ観測する。実点は存在しないが複素点は存在するため、
被覆の実点を含む片の上でさえ定数実現と同型にならない。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v w t
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {I : Type v} [Category.{w} I]
    {O : I ⥤ ZariskiSheaf X}

namespace RealTest

/-- 実数を係数とする。 -/
abbrev base := Spec (CommRingCat.of ℝ)

/-- 複素スペクトルを相対テストとして用いる。 -/
abbrev probe : Over base := Over.mk (Spec.map (CommRingCat.ofHom Complex.ofRealHom))

/-- 虚数単位の像は実数ではあり得ない。 -/
theorem no_point (f : base ⟶ probe.left) : False := by
  let g : ℂ →+* ℝ := (Spec.preimage (show base ⟶ Spec (CommRingCat.of ℂ) from f)).hom
  have h := congrArg g Complex.I_sq
  rw [map_pow,map_neg,map_one] at h
  exact (not_lt.mpr (sq_nonneg (g Complex.I))) (h.trans_lt neg_one_lt_zero)

/-- 一点を含む被覆片にはどちらのテストも持ち上がる。 -/
theorem lift {S : Scheme.{0}} (f : S ⟶ base) [IsOpenImmersion f] (x : S) :
    ∃ r : base ⟶ S, r ≫ f = 𝟙 base := by
  refine ⟨IsOpenImmersion.lift f (𝟙 base) ?_,IsOpenImmersion.lift_fac _ _ _⟩
  intro y _
  refine ⟨x,?_⟩
  apply PrimeSpectrum.ext
  exact ((f x : PrimeSpectrum ℝ).asIdeal.eq_bot_of_prime).trans
    (y : PrimeSpectrum ℝ).asIdeal.eq_bot_of_prime.symm

/-- 全ての式を満たす恒等観測。 -/
def diagram (A : ZariskiSheaf base) : Over (Loop.obs A) := Over.mk (𝟙 _)

/-- 観測を含む図式は同時分裂しない。 -/
theorem failure : ¬ split _ (diagram (relativePoints base probe)) := by
  rintro ⟨C,h⟩
  obtain ⟨i,x,_⟩ := C.exists_eq (⟨⊥,inferInstance⟩ : PrimeSpectrum ℝ)
  obtain ⟨r,hr⟩ := lift (C.f i) x
  obtain ⟨e⟩ := h i
  let a : Paths (Quiver.SingleObj Unit) := Quiver.SingleObj.star Unit
  let U := Over.mk (probe.hom ≫ r)
  let V := Over.mk r
  let z := (relativePointsEquiv base ((Over.map (C.f i)).obj U) probe).symm
    (Over.homMk (𝟙 _) (by simp [U, hr]))
  let y : LocallyConstant probe.left (e.values.obj a) :=
    (e.value.hom.app a).val.app (op U) z
  let w := (e.value.inv.app a).val.app (op V)
    (LocallyConstant.const base (y (⟨⊥,inferInstance⟩ : PrimeSpectrum ℂ)))
  exact no_point ((relativePointsEquiv base ((Over.map (C.f i)).obj V) probe) w).left

end RealTest

end SHIGURE.Transport.Execution.Marked.Change.Copy
