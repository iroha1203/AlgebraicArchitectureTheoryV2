import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Cells
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Edge
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.H1
import Mathlib.Order.Preorder.Finite

/-!
# 構成20.8　恒等分割と極大安全元の存在

## Implementation notes

恒等分割でも商型と元の型は異なる。商写像自身を全単射にし、これが誘導する
可視基底の置換と比較を同定する。支持部分集合や代表の選択を固定する方法では、
安全性の全称条件を検証できない。
-/

namespace SHIGURE.Coarsening

universe u

/-- 構成20.8 の恒等分割の商写像を全単射にする。逆写像は商の消去で得る。 -/
def Partition.discrete (X : Type u) [DecidableEq X] : X ≃ (⊥ : Partition X).Class where
  toFun := (⊥ : Partition X).proj
  invFun := Quotient.lift id (fun _ _ h => h)
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q (fun _ => rfl)

namespace Table

variable (M : Table.{u})

/-- 構成20.8 の恒等分割の場合、原始表と商表は商写像自身で同型になる。 -/
def discreteIso : Iso M (M.quotient ⊥) where
  s := Equiv.refl _
  t := Partition.discrete M.T
  v := Partition.discrete M.V
  read _ := rfl
  edge x y := by
    constructor
    · intro h
      refine ⟨?_, x, y, h, rfl, rfl⟩
      intro e
      have he : x = y := Partition.bot_injective e
      exact M.noLoop y (he ▸ h)
    · rintro ⟨_, v, w, h, hx, hy⟩
      have ex : v = x := Partition.bot_injective hx
      have ey : w = y := Partition.bot_injective hy
      exact ex ▸ ey ▸ h
  support x t := by
    constructor
    · exact fun h => ⟨x, t, h, rfl, rfl⟩
    · rintro ⟨v, u, h, hx, ht⟩
      have ex : v = x := Partition.bot_injective hx
      have et : u = t := Partition.bot_injective ht
      exact ex ▸ et ▸ h

/-- 構成20.8 の恒等分割で式 (20.4) は商の標準同定による名前替えそのものとなる。 -/
theorem visibleMap_bot (A : Set (⊥ : Partition M.T).Class) :
    M.visibleMap ⊥ A = M.discreteIso.rename
      (A := (⊥ : Partition M.T).proj ⁻¹' A) (B := A) (fun _ => Iff.rfl) :=
  cellMap_ext (M.visibleMap_compatible ⊥ A) (M.discreteIso.rename_compatible _) (fun _ => rfl)

/-- 構成20.8 の安全な候補の非空性。恒等分割は全範囲で安全。 -/
theorem safe_bot : M.Safe ⊥ := by
  intro A
  let h : ∀ t, t ∈ ((⊥ : Partition M.T).proj ⁻¹' A) ↔ M.discreteIso.t t ∈ A :=
    fun _ => Iff.rfl
  change Function.Bijective (induced _ (M.visibleMap_compatible ⊥ A))
  rw [induced_ext (M.visibleMap_compatible ⊥ A) (M.discreteIso.rename_compatible h)
    (fun _ => rfl)]
  exact M.discreteIso.rename_bijective h

/-- 構成20.8 の極大安全元の存在。有限な候補集合と恒等分割の安全性から従う。 -/
theorem exists_maximal_safe : ∃ R : M.Candidate, Maximal M.Safe R :=
  (Set.toFinite {R | M.Safe R}).exists_maximal ⟨⊥, M.safe_bot⟩

end Table
end SHIGURE.Coarsening
