import Formal.SHIGURE.Part5.Diagnostics.GlobalSquare

/-!
# 定理16.25　局所一次比較が誘導する p の余核

## Implementation notes

式(16.24b) の一次差制限の可換性を h、二つの局所同型の直和の全単射性を e とする。
交差上の部分空間 Z に値を取る写像を先に作り、その核で割る。次元の一致だけでは
式(16.25a) の射影を代表元から計算できないため、第一同型定理の標準同型を使う。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Gluing.Global
open LinearMap Defect

variable {k A B C D : Type*} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
    [AddCommGroup D] [Module k D] (r : A →ₗ[k] B) (s : C →ₗ[k] D)
    (L : A →ₗ[k] C) (T : B →ₗ[k] D)
    (h : ∀ x, T (r x) = s (L x)) (e : Function.Bijective L)

include e in
/-- 定理16.25 の p の単射性。局所同型の直和の単射性を核に制限する。 -/
theorem kerMap_injective : Function.Injective (kerMap r s L T h) := by
  intro x y hxy
  exact Subtype.ext (e.injective (congrArg Subtype.val hxy))

/-- 定理16.25 の P_f から Z への写像。局所比較の逆で戻し、式(16.24b) の可換性を使う。 -/
def toLost : Right s →ₗ[k] lost r T :=
  let E := LinearEquiv.ofBijective L e
  (r.comp (E.symm.toLinearMap.comp s.ker.subtype)).codRestrict (lost r T) fun y => by
    refine ⟨⟨E.symm y, rfl⟩, ?_⟩
    change T (r (E.symm y)) = 0
    rw [h]
    exact (congrArg s (E.apply_symm_apply y)).trans y.property

/-- 定理16.25 の局所同型の下で、toLost の交差上での値を計算する。 -/
theorem toLost_val (y : Right s) :
    (toLost r s L T h e y).val = r ((LinearEquiv.ofBijective L e).symm y) := rfl

/-- 定理16.25 の toLost の全射性。可換性で Z の原像を局所同型により P_f に移す。 -/
theorem toLost_surjective : Function.Surjective (toLost r s L T h e) := by
  intro z
  obtain ⟨x, hx⟩ := z.property.1
  have hy : s (L x) = 0 := by
    rw [← h, hx]
    exact z.property.2
  refine ⟨⟨L x, hy⟩, Subtype.ext ?_⟩
  rw [toLost_val]
  exact (congrArg r ((LinearEquiv.ofBijective L e).symm_apply_apply x)).trans hx

/-- 定理16.25 の P_f での完全性。局所比較の逆で戻した元の差制限が消える条件を使う。 -/
theorem kerMap_toLost_exact :
    Function.Exact (kerMap r s L T h) (toLost r s L T h e) := by
  intro y
  constructor
  · intro hy
    have hx : r ((LinearEquiv.ofBijective L e).symm y) = 0 :=
      congrArg Subtype.val hy
    exact ⟨⟨_, hx⟩, Subtype.ext ((LinearEquiv.ofBijective L e).apply_symm_apply y)⟩
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    rw [toLost_val, kerMap_val]
    exact (congrArg r ((LinearEquiv.ofBijective L e).symm_apply_apply x)).trans x.property

/-- 定理16.25 の同型 coker p ≃ Z。局所同型から得た完全性と全射性で構成する。 -/
def lostEquiv : Coker (kerMap r s L T h) ≃ₗ[k] lost r T :=
  (Submodule.quotEquivOfEq _ _ (kerMap_toLost_exact r s L T h e).linearMap_ker_eq.symm).trans
    ((toLost r s L T h e).quotKerEquivOfSurjective (toLost_surjective r s L T h e))

/-- 定理16.25 の局所同型の下で、lostEquiv は代表元を toLost で送る。 -/
theorem lostEquiv_mk (y : Right s) :
    lostEquiv r s L T h e (Submodule.Quotient.mk y) = toLost r s L T h e y := by
  rw [lostEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

end SHIGURE.Diagnostic.Gluing.Global
