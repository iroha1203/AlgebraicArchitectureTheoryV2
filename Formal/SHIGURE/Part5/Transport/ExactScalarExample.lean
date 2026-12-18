import Formal.SHIGURE.Part5.Transport.ExactExample

/-!
# 構成14.4　状態の反転と係数の符号変更

## Implementation notes

二つの座標変更はいずれも整数と二値の担体を保つ。状態を反転する同型と、
さらに係数の符号まで変える同型を同じ実現で検査する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Exact.Sample

/-- 状態を反転し、係数に指定の全単射を作用させる。 -/
def edit (f : ℤ ≃ ℤ) : ∀ s, states s ≃ states s
  | none => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  | some true => Equiv.refl _
  | some false => f

/-- 状態のみの反転は許される。 -/
def chart : Native.Chart sample where
  Y := states
  t := edit (Equiv.refl ℤ)
  same _ := rfl
  fixed _ _ := HEq.rfl

/-- 係数も反転する担体の同型。 -/
def sign : ℤ ≃ ℤ := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩

/-- 同じ実現の座標変更に対する係数条件の肯定と否定。 -/
theorem chart_test :
    Values.Fixes ((Values.read Unit).map (Native.changeIso sample states (edit (Equiv.refl ℤ))).hom) ∧
    ¬ Values.Fixes ((Values.read Unit).map (Native.changeIso sample states (edit sign)).hom) := by
  refine ⟨chart.fixes,fun h => ?_⟩
  have bad := ((Values.fixes_read _).mp h ()).2 (1 : ℤ)
  rw [Native.changeIso_hom_apply] at bad
  have hx : (-1 : ℤ) = 1 := eq_of_heq bad
  exact (by decide : (-1 : ℤ) ≠ 1) hx

/-- 同じ底の上で状態の反転を指定した完全な輸送。 -/
def swapped : Choice reading (Iso.refl base) where
  obj := Native.change sample states chart.t
  iso := Native.changeIso sample states chart.t
  scalar := chart.fixes
  same := rfl
  over := by
    change 𝟙 base.lang ≫ 𝟙 base.lang = frame.hom.lang ≫ 𝟙 base.lang
    rw [frame_fixed]

/-- 状態が動くときにも実現の標準射の係数成分は元を固定する。 -/
theorem fixed_one :
    swapped.lift.hom.map.state.onSort none true = false ∧
    HEq (swapped.lift.hom.map.state.onSort (some false) (1 : ℤ)) (1 : ℤ) :=
  ⟨Native.changeIso_hom_apply sample states chart.t none true,
    Native.scalar_map swapped.lift.hom () (1 : ℤ)⟩

end SHIGURE.Transport.Exact.Sample
