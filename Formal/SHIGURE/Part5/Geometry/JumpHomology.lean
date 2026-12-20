import Formal.SHIGURE.Part5.Geometry.JumpPeriod

/-!
# 例16.11　閉路を持つ値だけによる一次コホモロジーの表示

## Implementation notes

構成16.2a の全辺が見える一ラベルの周期を、各値が全辺を支えるとは限らない場合に拡張する。
欠けた辺を持つ値は周期の座標を作らない。全ての辺関数が閉じているので、
辺関数から類への標準射と一周和の核の一致を使って商加群を同定する。
-/

open CategoryTheory
open SHIGURE.Diagnostic.Gluing
noncomputable section
universe u v r
namespace SHIGURE.Diagnostic.Jump

variable {T : Type u} {I : Type v} (P : Area Triangle.cells T I) (Λ : Type r) [CommRing Λ]

/-- 例16.11 の辺関数から一次コホモロジーへの標準射。 -/
def toClass : Family.C1 P.cells Λ →ₗ[Λ] (P.complex Λ).homology 1 where
  toFun z := classOf (P.complex Λ) 1 (closed P Λ z)
  map_add' x y := map_add (classOf (P.complex Λ) 1) (closed P Λ x) (closed P Λ y)
  map_smul' r x := map_smul (classOf (P.complex Λ) 1) r (closed P Λ x)

/-- 例16.11 の標準射を辺関数のコサイクルから計算する。 -/
theorem toClass_apply (z : Family.C1 P.cells Λ) :
    toClass P Λ z = classOf (P.complex Λ) 1 (closed P Λ z) := rfl

/-- 例16.11 の一次の類は全て辺関数で表せる。 -/
theorem toClass_surjective : Function.Surjective (toClass P Λ) := by
  intro y
  obtain ⟨z, rfl⟩ := classOf_surjective (P.complex Λ) 1 y
  exact ⟨z.val, rfl⟩

/-- 例16.11 の一次の類の消滅条件は、全辺を支える全ての値で周期が消えること。 -/
theorem ker_toClass : (toClass P Λ).ker = (period P Λ).ker := by
  rw [ker_period]
  ext z
  rw [LinearMap.mem_ker, toClass_apply, classOf_eq_zero_iff]
  rfl

/-- 例16.11 の一次コホモロジーは全辺を支えるラベル上の関数加群に同型。 -/
def periodEquiv :
    (P.complex Λ).homology 1 ≃ₗ[Λ] ({i // Full P i} → Λ) :=
  ((toClass P Λ).quotKerEquivOfSurjective (toClass_surjective P Λ)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_toClass P Λ)).trans
      ((period P Λ).quotKerEquivOfSurjective (period_surjective P Λ)))

/-- 例16.11 の同型は辺の代表元に一周和を適用する。 -/
theorem periodEquiv_apply (z : Family.C1 P.cells Λ) :
    periodEquiv P Λ (toClass P Λ z) = period P Λ z := by
  let e := (toClass P Λ).quotKerEquivOfSurjective (toClass_surjective P Λ)
  have h : e.symm (toClass P Λ z) = Submodule.Quotient.mk z :=
    e.symm_apply_eq.mpr (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  rw [periodEquiv, LinearEquiv.trans_apply, h, LinearEquiv.trans_apply]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- 例16.11 の全辺で見えるラベルがなければ一次コホモロジーは零。 -/
theorem subsingleton_of_not_full (e : ∀ i, ¬ Full P i) :
    Subsingleton ((P.complex Λ).homology 1) := by
  letI : IsEmpty {i // Full P i} := ⟨fun i => e _ i.property⟩
  exact (periodEquiv P Λ).injective.subsingleton

end SHIGURE.Diagnostic.Jump
