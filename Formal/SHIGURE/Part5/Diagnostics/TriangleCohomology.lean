import Formal.SHIGURE.Part5.Diagnostics.TrianglePrimitive

/-!
# 構成16.2a　面なし三角形の一次コホモロジー

## Implementation notes

全ての辺関数が閉じているので、辺関数から類への全射と周期への全射の核を比較する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Diagnostic.Triangle

variable (Λ : Type*) [CommRing Λ]

/-- 構成16.2a の辺関数にその類を対応させる線形写像。 -/
def toClass : Edges Λ →ₗ[Λ] input.H Λ 1 where
  toFun z := classOf (input.complex Λ) 1 (closed Λ z)
  map_add' x y := map_add (classOf (input.complex Λ) 1) (closed Λ x) (closed Λ y)
  map_smul' r x := map_smul (classOf (input.complex Λ) 1) r (closed Λ x)

/-- 構成16.2a の類への射影を定義16.1 の標準射で計算する。 -/
theorem toClass_apply (z : Edges Λ) :
    toClass Λ z = classOf (input.complex Λ) 1 (closed Λ z) := rfl

/-- 構成16.2a の類は全て辺関数から得られる。 -/
theorem toClass_surjective : Function.Surjective (toClass Λ) := by
  intro y
  obtain ⟨z,rfl⟩ := classOf_surjective (input.complex Λ) 1 y
  exact ⟨z.val, rfl⟩

/-- 構成16.2a の零類はちょうど周期零の辺関数で表される。 -/
theorem ker_toClass : (toClass Λ).ker = (period Λ).ker := by
  rw [← range_d_eq_ker_period]
  ext z
  rw [LinearMap.mem_ker, toClass_apply, classOf_eq_zero_iff]
  rfl

/-- 構成16.2a の周期が誘導する同型。定義16.1 と同じ任意の可換係数環で成り立つ。 -/
def periodEquiv : (input.H Λ 1) ≃ₗ[Λ] Λ :=
  ((toClass Λ).quotKerEquivOfSurjective (toClass_surjective Λ)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_toClass Λ)).trans
      ((period Λ).quotKerEquivOfSurjective fun t => ⟨first Λ t, period_first Λ t⟩))

/-- 構成16.2a の同型は代表元の周期を返す。 -/
theorem periodEquiv_apply (z : Edges Λ) : periodEquiv Λ (toClass Λ z) = period Λ z := by
  let e := (toClass Λ).quotKerEquivOfSurjective (toClass_surjective Λ)
  have h : e.symm (toClass Λ z) = Submodule.Quotient.mk z :=
    e.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  unfold periodEquiv
  rw [LinearEquiv.trans_apply, h, LinearEquiv.trans_apply]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- 構成16.2a の非自明な可換係数環では、周期 1 の類が非零。 -/
theorem first_one_ne_zero [Nontrivial Λ] : toClass Λ (first Λ 1) ≠ 0 :=
  mt (class_first_eq_zero_iff Λ 1).mp one_ne_zero

end SHIGURE.Diagnostic.Triangle
