import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Intersection
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Period

/-!
# 例20.15　交差の類とその持ち上げの値

## Implementation notes

第一領域で w₀ だけに 1 を置く関数を、頂点の元の名前で定義する。第二領域側の
持ち上げは零とする。和集合の辺にも同様に名前を使うと、可視性の証明とは
独立に定理20.14 の一点支持の周期計算を利用できる。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の第一領域の細かい側。 -/
abbrev leftArea := (fineArea k).part (leftFiber k)

/-- 例20.15 の第二領域の細かい側。 -/
abbrev rightArea := (fineArea k).part (rightFiber k)

/-- 例20.15 の和集合の細かい側。 -/
abbrev unionArea := (fineArea k).part (leftFiber k ∪ rightFiber k)

/-- 例20.15 の頂点関数の指定。 -/
def spike (p : C k × Bool) : Λ := if p = w 0 then 1 else 0

/-- 例20.15 での第一領域の三頂点での値。 -/
theorem spike_values : spike k Λ (w (-1)) = 0 ∧ spike k Λ (v 0) = 0 ∧ spike k Λ (w 0) = 1 := by
  simp [spike, v, w]

/-- 例20.15 の実セル交差の零次の閉元。辺がないので任意の頂点値が閉じる。 -/
def zeta : LinearMap.ker (((fineMeet k).cells ()).d0 Λ) :=
  ⟨fun p => spike k Λ p.val, funext fun e => ((meet_no_edges k).false e).elim⟩

/-- 例20.15 の交差の類 z。 -/
def z : ((fineMeet k).complex Λ).homology 0 := singleClass (fineMeet k) Λ (zeta k Λ)

/-- 例20.15 の z は指定した頂点順で (0,1)。 -/
theorem z_coord : meetCoord k Λ (z k Λ) = (0, 1) := by
  rw [z, meetCoord_class]
  exact Prod.ext (spike_values k Λ).1 (spike_values k Λ).2.2

/-- 例20.15 の第一領域への持ち上げ。 -/
def sideX : Family.C0 (leftArea k).cells Λ := fun _ p => spike k Λ p.val

/-- 例20.15 の和集合上で a₀ だけに 1 を置く辺関数。 -/
def unionPulse : Family.C1 (unionArea k).cells Λ :=
  fun _ e => if e.val.val = (0, false) then 1 else 0

/-- 例20.15 の和集合上の辺関数は定理20.14 の全支持の代表と値が一致。 -/
theorem unionPulse_value (e : ((unionArea k).cells ()).E) (f : (full k).E)
    (h : e.val = f.val) : unionPulse k Λ () e = pulse k Λ 1 f := by
  unfold unionPulse pulse
  rw [h]

/-- 例20.15 の和集合で a₀ の一点支持の辺関数は閉元。 -/
def unionCycle : LinearMap.ker (((unionArea k).complex Λ).d 1 (1+1)).hom :=
  ⟨unionPulse k Λ, by
    rw [LinearMap.mem_ker]
    change (((unionArea k).complex Λ).d 1 2).hom (unionPulse k Λ) = 0
    rw [Family.complex_d_one]
    exact funext fun _ => funext fun f => Empty.elim f.val⟩

end
end SHIGURE.LawSupport.Cycle
