import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Table

/-!
# 構成20.8　原始入力の同型

## Implementation notes

有限表の列挙順に依存せず、三つの台の全単射で表の間の同型を定める。
同一の添字型の置換だけでは、定理20.9 で別の入力へ選択を移すことができない。
商表の比較に必要な性質は原始表の三条件から導出する。
-/

namespace SHIGURE.Coarsening.Table

universe u

/-- 構成20.8 の同型の原始条件。reading と辺・支持の表だけを比較する。 -/
@[ext] structure Iso (M N : Table.{u}) where
  /-- 入力の全単射。 -/
  s : M.S ≃ N.S
  /-- 観測値の全単射。 -/
  t : M.T ≃ N.T
  /-- 頂点の全単射。 -/
  v : M.V ≃ N.V
  /-- reading との可換性。 -/
  read : ∀ x, t (M.read x) = N.read (s x)
  /-- 有向辺表の両方向の保存。 -/
  edge : ∀ x y, M.edge x y ↔ N.edge (v x) (v y)
  /-- 頂点支持の両方向の保存。 -/
  support : ∀ x y, M.support x y ↔ N.support (v x) (t y)

namespace Iso

variable {M N K L : Table.{u}}

/-- 定理20.9 の恒等同型。 -/
@[simps] def refl (M : Table.{u}) : Iso M M where
  s := Equiv.refl _
  t := Equiv.refl _
  v := Equiv.refl _
  read _ := rfl
  edge _ _ := Iff.rfl
  support _ _ := Iff.rfl

/-- 構成20.8 の逆同型も三つの原始条件を満たす。 -/
@[simps] def symm (a : Iso M N) : Iso N M where
  s := a.s.symm
  t := a.t.symm
  v := a.v.symm
  read x := by
    apply a.t.injective
    rw [Equiv.apply_symm_apply, a.read, Equiv.apply_symm_apply]
  edge x y := by
    rw [a.edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  support x y := by
    rw [a.support, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- 定理20.9 の同型の合成。 -/
@[simps] def trans (a : Iso M N) (b : Iso N K) : Iso M K where
  s := a.s.trans b.s
  t := a.t.trans b.t
  v := a.v.trans b.v
  read x := by rw [Equiv.trans_apply, a.read, b.read]; rfl
  edge x y := (a.edge x y).trans (b.edge _ _)
  support x y := (a.support x y).trans (b.support _ _)

/-- `trans` に左から恒等同型を合成する簡約。 -/
theorem refl_trans (a : Iso M N) : (refl M).trans a = a := by
  apply Iso.ext <;> rfl

/-- `trans` に右から恒等同型を合成する簡約。 -/
theorem trans_refl (a : Iso M N) : a.trans (refl N) = a := by
  apply Iso.ext <;> rfl

/-- `trans` の結合則。 -/
theorem trans_assoc (a : Iso M N) (b : Iso N K) (c : Iso K L) :
    (a.trans b).trans c = a.trans (b.trans c) := by
  apply Iso.ext <;> rfl

/-- `symm` を合成して得る始域の恒等同型。 -/
theorem trans_symm (a : Iso M N) : a.trans a.symm = refl M := by
  apply Iso.ext <;> apply Equiv.ext <;> intro x <;> exact Equiv.symm_apply_apply _ _

/-- `symm` を合成して得る終域の恒等同型。 -/
theorem symm_trans (a : Iso M N) : a.symm.trans a = refl N := by
  apply Iso.ext <;> apply Equiv.ext <;> intro x <;> exact Equiv.apply_symm_apply _ _

end Iso
end SHIGURE.Coarsening.Table
