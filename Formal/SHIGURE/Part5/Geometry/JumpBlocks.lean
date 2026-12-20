import Formal.SHIGURE.Part5.Geometry.JumpRead
import Formal.SHIGURE.Part5.Diagnostics.ConfluenceInput

/-!
# 例16.11　全辺の見える値ブロックの分類

## Implementation notes

原始定数を false、台帳の係数を true として定義16.1 の実現値に写す。
この二つをそのままラベルに使うと、係数が零のときに同じブロックを二度数えてしまう。
そこで全辺の見えるラベルの部分型と明示的な全単射を作り、命題16.10 の各領域を
同じラベルで計算する。幾何点の値域 W から使うのは原始定数の零だけである。
-/

open SHIGURE.Diagnostic.Gluing
noncomputable section
universe v
namespace SHIGURE.Diagnostic.Jump

variable {W : Type v} [Zero W] (t : W)

/-- 例16.11 の増加例のラベル。原始定数と台帳の係数は辺 0 と辺 2 で実現する。 -/
def riseLabel (c : Bool) : Label (Scalar.data (rising t)).value :=
  ⟨(), if c then t else 0, (if c then 2 else 0, ()), by cases c <;> rfl⟩

/-- 例16.11 の減少例のラベル。辺 0 の二つの Source で両方の値を実現する。 -/
def fallLabel (c : Bool) : Label (Scalar.data (falling t)).value :=
  ⟨(), if c then t else 0, (0, c), rfl⟩

/-- 例16.11 の増加例で選んだ Source から `riseLabel` の実現値を取り出す。 -/
theorem riseLabel_val (c : Bool) : (riseLabel t c).2.val = if c then t else 0 := rfl

/-- 例16.11 の減少例で選んだ Source から `fallLabel` の実現値を取り出す。 -/
theorem fallLabel_val (c : Bool) : (fallLabel t c).2.val = if c then t else 0 := rfl

omit [Zero W] in
/-- 例16.11 では指定式が一つなので実現値でラベルの等しさを判定できる。 -/
private theorem label_ext {J : Type} {a : Unit → Fin 3 × J → W}
    {i k : Label (Scalar.data a).value} (h : i.2.val = k.2.val) : i = k :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext h))

/-- 例16.11 の増加例に現れる値は、辺番号に従い `riseLabel` の二候補で尽きる。 -/
theorem riseLabel_surjective : Function.Surjective (riseLabel t) := by
  intro i
  obtain ⟨s, hs⟩ := i.2.property
  refine ⟨decide (s.1 = 2), label_ext ?_⟩
  rw [riseLabel_val, ← hs, Scalar.data_value, rising_apply]
  simp only [decide_eq_true_eq]

/-- 例16.11 の減少例の各値は、実現する Source の第二成分が指定する。 -/
theorem fallLabel_surjective : Function.Surjective (fallLabel t) := by
  intro i
  obtain ⟨s, hs⟩ := i.2.property
  exact ⟨s.2, label_ext hs⟩

/-- 例16.11 の合流前は、係数の非零性によって二つの実現値が区別できる。 -/
private theorem value_injective (ht : t ≠ 0) :
    Function.Injective (fun c : Bool => if c then t else 0) := by
  intro c d
  cases c <;> cases d <;> simp [ht, Ne.symm ht]

/-- 例16.11 の増加例の非零点では原始定数と台帳の係数のラベルは相異なる。 -/
theorem riseLabel_injective (ht : t ≠ 0) : Function.Injective (riseLabel t) := by
  intro c d h
  exact value_injective t ht (congrArg (fun i => i.2.val) h)

/-- 例16.11 の減少例の非零点では原始定数と台帳の係数のラベルは相異なる。 -/
theorem fallLabel_injective (ht : t ≠ 0) : Function.Injective (fallLabel t) := by
  intro c d h
  exact value_injective t ht (congrArg (fun i => i.2.val) h)

/-- 例16.11 の増加例。辺 0 と辺 2 の読み出しが一致するときに限り全辺が見える。 -/
theorem full_rising_iff (i : Label (Scalar.data (rising t)).value) :
    Full (ofInput (diagram (rising t))) i ↔ t = 0 := by
  rw [full_iff]
  constructor
  · intro h
    obtain ⟨_, h₀⟩ := h 0
    obtain ⟨_, h₂⟩ := h 2
    exact h₂.trans h₀.symm
  · intro ht j
    obtain ⟨s, hs⟩ := i.2.property
    refine ⟨(), ?_⟩
    rw [← hs, Scalar.data_value]
    simp [rising_apply, ht]

/-- 例16.11 の増加例の非零点で、三角形全体の見えるラベルは存在しない。 -/
theorem isEmpty_full_rising (ht : t ≠ 0) :
    IsEmpty {i // Full (ofInput (diagram (rising t))) i} :=
  ⟨fun i => ht ((full_rising_iff t i.val).mp i.property)⟩

/-- 例16.11 の減少例。各辺に両方の値の Source があるため、全ラベルで一周できる。 -/
theorem full_falling (i : Label (Scalar.data (falling t)).value) :
    Full (ofInput (diagram (falling t))) i := by
  obtain ⟨s, hs⟩ := i.2.property
  exact (full_iff _ i).mpr fun _ => ⟨s.2, hs⟩

/-- 例16.11 の増加例の零点で、閉路を持つ唯一のブロックを零ラベルで指定する。 -/
def riseZeroEquiv (ht : t = 0) :
    Unit ≃ {i // Full (ofInput (diagram (rising t))) i} where
  toFun _ := ⟨riseLabel t false, (full_rising_iff t _).mpr ht⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    obtain ⟨c, hc⟩ := riseLabel_surjective t i.val
    change riseLabel t false = i.val
    rw [← hc]
    apply label_ext
    simp [riseLabel_val, ht]

/-- 例16.11 の減少例の零点で、二種類の Source を持つ同一の三角形を一度数える。 -/
def fallZeroEquiv (ht : t = 0) :
    Unit ≃ {i // Full (ofInput (diagram (falling t))) i} where
  toFun _ := ⟨fallLabel t false, full_falling t _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    obtain ⟨c, hc⟩ := fallLabel_surjective t i.val
    change fallLabel t false = i.val
    rw [← hc]
    apply label_ext
    simp [fallLabel_val, ht]

/-- 例16.11 の減少例の非零点で、二つの三角形を原始定数と係数の順に取る。 -/
def fallEquiv (ht : t ≠ 0) :
    Bool ≃ {i // Full (ofInput (diagram (falling t))) i} :=
  Equiv.ofBijective (fun c => ⟨fallLabel t c, full_falling t _⟩) (by
    constructor
    · exact fun _ _ h => fallLabel_injective t ht (congrArg Subtype.val h)
    · intro i
      obtain ⟨c, hc⟩ := fallLabel_surjective t i.val
      exact ⟨c, Subtype.ext hc⟩)

/-- 例16.11 の増加例の零点で `riseZeroEquiv` が選ぶ実現値のラベル。 -/
theorem riseZeroEquiv_apply (ht : t = 0) :
    (riseZeroEquiv t ht ()).val = riseLabel t false := rfl

/-- 例16.11 の減少例の零点で `fallZeroEquiv` が選ぶ実現値のラベル。 -/
theorem fallZeroEquiv_apply (ht : t = 0) :
    (fallZeroEquiv t ht ()).val = fallLabel t false := rfl

/-- 例16.11 の減少例の非零点で `fallEquiv` が選ぶ二つの実現値のラベル。 -/
theorem fallEquiv_apply (ht : t ≠ 0) (c : Bool) :
    (fallEquiv t ht c).val = fallLabel t c := rfl

omit [Zero W] in
/-- 例16.11 の恒等 reading を使って命題16.10 の領域を Source 上で計算する。 -/
private theorem diagram_valueRegion {J : Type} [Finite J] (a : Unit → Fin 3 × J → W)
    (i : Label (Scalar.data a).value) :
    (diagram a).valueRegion () i.2 = {s | a () s = i.2.val} :=
  preimage_labelSet _ _ (diagram a).surj (diagram a).sufficient i

/-- 例16.11 の増加例の非零点で、零の領域は二辺の道の Source からなる。 -/
theorem rise_valueRegion_false (ht : t ≠ 0) :
    (diagram (rising t)).valueRegion () (riseLabel t false).2 = {s | s.1 ≠ 2} := by
  rw [diagram_valueRegion, riseLabel_val]
  ext s
  by_cases h : s.1 = 2 <;> simp [rising_apply, h, ht]

/-- 例16.11 の増加例の非零点で、係数の領域は残る一辺の Source からなる。 -/
theorem rise_valueRegion_true (ht : t ≠ 0) :
    (diagram (rising t)).valueRegion () (riseLabel t true).2 = {s | s.1 = 2} := by
  rw [diagram_valueRegion, riseLabel_val]
  ext s
  by_cases h : s.1 = 2 <;> simp [rising_apply, h, Ne.symm ht]

/-- 例16.11 の減少例の非零点では、各領域が各辺の一方の Source を選ぶ。 -/
theorem fall_valueRegion (ht : t ≠ 0) (c : Bool) :
    (diagram (falling t)).valueRegion () (fallLabel t c).2 = {s | s.2 = c} := by
  rw [diagram_valueRegion]
  exact Set.ext fun _ => (value_injective t ht).eq_iff

/-- 例16.11 の増加例の零点では、両方の指定で全 Source の領域を得る。 -/
theorem rise_valueRegion_zero (ht : t = 0) (c : Bool) :
    (diagram (rising t)).valueRegion () (riseLabel t c).2 = Set.univ := by
  rw [diagram_valueRegion, riseLabel_val]
  simp [rising_apply, ht]

/-- 例16.11 の減少例の零点では、両方の指定で全 Source の領域を得る。 -/
theorem fall_valueRegion_zero (ht : t = 0) (c : Bool) :
    (diagram (falling t)).valueRegion () (fallLabel t c).2 = Set.univ := by
  rw [diagram_valueRegion, fallLabel_val]
  simp [falling_apply, ht]

end SHIGURE.Diagnostic.Jump
