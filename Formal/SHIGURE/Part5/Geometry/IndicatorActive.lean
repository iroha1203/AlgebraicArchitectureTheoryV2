import Formal.SHIGURE.Part5.Geometry.IndicatorRead

/-!
# 補題D.2　指示条件と閉路を持つブロック

## Implementation notes

最初の辺で同じ値が必ず零になるので、周期のあるブロックは高々一つである。
値の型に零以外の代数演算を課さず、幾何点で評価した後にも同じ議論を使う。
-/

universe v
noncomputable section
namespace SHIGURE.Diagnostic.Indicator

variable {r : ℕ} {W : Type v} [Zero W] (g : Fin r → W) (h : W)

/-- 補題D.2 で最初の閉路辺が実現するラベル。 -/
def zeroLabel : Value (read g h) := ⟨(), 0, some 0, read_zero g h⟩

/-- 補題D.2 の周期が残る値は零だけである。 -/
theorem eq_zeroLabel {i : Value (read g h)} (p : Active (read g h) i) :
    i = zeroLabel g h := by
  obtain ⟨⟨⟩, w⟩ := i
  exact congrArg (Sigma.mk ()) (Subtype.ext ((p.2 0).symm.trans (read_zero g h)))

/-- 補題D.2 の条件。全支持との不一致には h の非零性が必要で、
閉路の全辺での一致には g の各成分の消滅が必要十分である。 -/
theorem active_zeroLabel_iff :
    Active (read g h) (zeroLabel g h) ↔ (∀ j, g j = 0) ∧ h ≠ 0 := by
  constructor
  · intro p
    refine ⟨fun j => ?_, Ne.symm p.1⟩
    rw [← read_succ g h j]
    exact p.2 _
  · rintro ⟨hg, hh⟩
    refine ⟨Ne.symm hh, fun j => ?_⟩
    change read g h (some j) = 0
    simp [read_some, hg]

/-- 補題D.2 の指示条件は周期のあるブロックの存在と同値。 -/
theorem exists_active_iff :
    (∃ i, Active (read g h) i) ↔ (∀ j, g j = 0) ∧ h ≠ 0 := by
  rw [← active_zeroLabel_iff]
  exact ⟨fun ⟨_, p⟩ => eq_zeroLabel g h p ▸ p, fun p => ⟨_, p⟩⟩

/-- 補題D.2 の指示条件が成立するとき、周期を取るラベルはちょうど一つ。 -/
def activeEquiv (p : (∀ j, g j = 0) ∧ h ≠ 0) :
    Unit ≃ {i // Active (read g h) i} where
  toFun _ := ⟨_, (active_zeroLabel_iff g h).mpr p⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := Subtype.ext (eq_zeroLabel g h i.property).symm

end SHIGURE.Diagnostic.Indicator
