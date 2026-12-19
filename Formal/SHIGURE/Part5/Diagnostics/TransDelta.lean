import Formal.SHIGURE.Part5.Diagnostics.TransBase
import Mathlib.Algebra.Homology.ConcreteCategory

/-!
# 定理16.6　持ち上げの微分による連結射の計算

## Implementation notes

定義16.1 の `classOf` と mathlib の `cyclesMk` を、コサイクルの包含が単射であることから
照合する。これにより、代表を選ぶ新たな写像を定義せず、定理16.6 の短完全列の
`δ_apply` を任意の持ち上げに対して使える。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

/-- 定理16.6 の連結射に使う `classOf` の API。定義16.1 の微分の核に属することが
`cyclesMk` の要求する閉性を与える。 -/
private theorem classOf_cyclesMk (D : CochainComplex (ModuleCat.{u} ℚ) ℤ) (n : ℤ)
    (z : LinearMap.ker (D.d n (n+1)).hom) :
    classOf D n z = D.homologyπ n
      (D.cyclesMk (i := n) z.val (n+1) ((ComplexShape.up ℤ).next_eq' rfl) z.property) := by
  apply congrArg (D.homologyπ n)
  apply (ModuleCat.mono_iff_injective (D.iCycles n)).mp inferInstance
  change ((cocyclesIso D n).inv ≫ D.iCycles n) z = _
  rw [cocyclesIso_inv_iCycles]
  exact (D.i_cyclesMk (i := n) z.val (n+1) ((ComplexShape.up ℤ).next_eq' rfl) z.property).symm

variable {K M : Cells.{u}} (m : CellMap K M) (hm : m.Compatible)

/-- 構成16.5 の `direct` の API。命題16.2 の対応から作った順像係数複体は
定義16.1 の三項の零延長なので、任意の二次コチェインが閉じる。 -/
theorem closed_two (y : Tiles m → ℚ) :
    y ∈ LinearMap.ker ((direct m hm).d 2 3).hom :=
  LinearMap.mem_ker.mpr rfl

/-- 定理16.6 証明第3段階の `connect` の API。命題16.2 の対応について
`hx` は一次閉元の持ち上げ、`hy` はその微分が構成16.5 の評価で得られるという条件。
短完全性は `shortExact` が与える。 -/
theorem connect_class (z : LinearMap.ker (l₂ m).dualMap) (x : K.E → ℚ) (y : Tiles m → ℚ)
    (hx : ρ₁ m x = z.val) (hy : (eps m hm).f 2 y = K.d1 ℚ x) :
    connect m hm (classOf (Q m hm) 1 z) =
      classOf (direct m hm) 2 ⟨y, closed_two m hm y⟩ := by
  rw [classOf_cyclesMk, classOf_cyclesMk]
  exact (shortExact m hm).δ_apply 1 2 rfl z.val z.property x hx y hy
    3 ((ComplexShape.up ℤ).next_eq' rfl)

end SHIGURE.Diagnostic.Image
