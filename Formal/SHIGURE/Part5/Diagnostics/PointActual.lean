import Formal.SHIGURE.Part5.Diagnostics.PointResidual

/-!
# 例16.7　Law 値診断の比較の余核

## Implementation notes

命題16.2 の `comparison` は可視セル上の族に作用し、定理16.6 の `T` は原始セル上で
定義される。粗側では両者の始域が零になるため、像による商をそれぞれ元の細側に戻す。
細側は構成16.2a と同じ向きの周期で同定する。次元の一致だけで同型を選ぶと、
辺関数をそのまま退化部分に制限したときの値が保証されない。
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace SHIGURE.Diagnostic.Image.Point
open Triangle

/-- 例16.7 の可視性の判定。唯一の Source が支持制限に残るとき、かつそのときに限り、
Law 値 0 のラベルの各辺が定義16.1 の可視セルに残る。 -/
theorem edge_visible_iff (B : Set PUnit.{1}) (a : Label data.value) (i : Fin 3) :
    (∃ t ∈ (input.support.restrict B).e i, t ∈ labelSet data.value input.q input.surj a) ↔
      PUnit.unit ∈ B := by
  rw [input.visible_iff, label_eq a]
  constructor
  · rintro ⟨⟨⟩, h, _⟩
    exact h.2
  · intro h
    exact ⟨PUnit.unit, ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, h⟩, value_zero _ _⟩

/-- 例16.7 の `comparison` のセル対応。命題16.2 の支持条件 `supports` で可視セルに
制限しても元の三辺は全て退化する。 -/
theorem labelMap_edge (a : Label data.value) (i : Fin 3) :
    (input.labelMap coarse collapse id rfl supports a).e (edge a i) = none :=
  (collapse.visibleMap_e_eq_none_iff input.mono coarse.mono supports
    (input.maps_label coarse id rfl a) (edge a i)).mpr (vertical i).1

/-- 例16.7 の粗側の診断コホモロジー。定義16.1 の可視辺は一点の辺の部分型なので空。 -/
theorem coarse_diagnostic_H : IsZero (coarse.H ℚ 1) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  apply ShortComplex.exact_of_isZero_X₂
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun _ _ => funext fun _ => funext fun e => Empty.elim e.val⟩

/-- 例16.7 の細側の同定。構成16.2a の周期を §16.3 の有理係数で用いる。 -/
def fineEquiv : input.H ℚ 1 ≃ₗ[ℚ] (Triangle.cells.cochains ℚ).homology 1 :=
  periodEquiv ℚ ≪≫ₗ cycleEquiv.symm

/-- 例16.7 の `fineEquiv` は構成16.2a の可視辺の値を原始辺の同じ座標へ移す。 -/
theorem fineEquiv_apply (z : Edges ℚ) :
    fineEquiv (toClass ℚ z) =
      classOf (Triangle.cells.cochains ℚ) 1 (cycleClosed (edgeEquiv ℚ z)) := by
  apply cycleEquiv.injective
  rw [cycleEquiv_apply, fineEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    periodEquiv_apply, period_eq_sum]

/-- 例16.7 の余核を取る前の像。命題16.2 の比較の粗側は `coarse_diagnostic_H` で消える。 -/
theorem comparison_range :
    LinearMap.range (HomologicalComplex.homologyMap comparison 1).hom = ⊥ := by
  letI := ModuleCat.subsingleton_of_isZero coarse_diagnostic_H
  apply LinearMap.range_eq_bot.mpr
  exact LinearMap.ext fun x => (congrArg _ (Subsingleton.elim x 0)).trans (map_zero _)

/-- 例16.7 の主同型。命題16.2 の診断比較の余核を、粗側一点の消滅と
定理16.6 の標準射 `defectEquiv` により局所ファイバー項に同定する。 -/
def comparisonDefectEquiv :
    Defect.Coker (HomologicalComplex.homologyMap comparison 1).hom ≃ₗ[ℚ]
      LinearMap.ker (τ collapse compatible) :=
  Submodule.quotEquivOfEqBot _ comparison_range ≪≫ₗ fineEquiv ≪≫ₗ
    (Submodule.quotEquivOfEqBot (T collapse compatible).range (by
      letI := ModuleCat.subsingleton_of_isZero coarse_H
      apply LinearMap.range_eq_bot.mpr
      exact LinearMap.ext fun x =>
        (congrArg _ (Subsingleton.elim x 0)).trans (map_zero _))).symm ≪≫ₗ defectEquiv

/-- 例16.7 の `comparisonDefectEquiv` は定理16.6 の退化部分への制限を
構成16.2a の同じ辺関数に適用した値を与える。 -/
theorem comparisonDefectEquiv_apply (z : Edges ℚ) :
    (comparisonDefectEquiv (Submodule.Quotient.mk (toClass ℚ z))).val =
      toR collapse compatible
        (classOf (Triangle.cells.cochains ℚ) 1 (cycleClosed (edgeEquiv ℚ z))) := by
  simp only [comparisonDefectEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEqBot_apply_mk,
    Submodule.quotEquivOfEqBot_symm_apply, defectEquiv_apply, fineEquiv_apply]

/-- 例16.7 の余核の周期公式。構成16.2a の唯一の実現ラベルで三辺を巡回順に読むと
適合空間での周期と一致する。 -/
theorem comparisonDefectEquiv_period (z : Edges ℚ) (a : Label data.value) :
    residualPeriod (comparisonDefectEquiv (Submodule.Quotient.mk (toClass ℚ z))).val =
      z a (edge a 0) + z a (edge a 1) + z a (edge a 2) := by
  rw [comparisonDefectEquiv_apply, residualPeriod_apply, cycleEquiv_apply, ← period_eq_sum,
    label_eq a, period_apply]

end SHIGURE.Diagnostic.Image.Point
