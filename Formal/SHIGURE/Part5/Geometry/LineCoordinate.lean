import Formal.SHIGURE.Part5.Geometry.LineInput

/-!
# 定理D.3　単項演算の係数のチャートでの復元

## Implementation notes

定理D.3 の指定生成元を選んだチャートでは未選択列はない。各演算の一つの係数を
構成6.4 の原始演算の変数とし、実際の自由実現と相互に移す。
-/

open SHIGURE.TensorRealization SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Marked MvPolynomial
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Line

variable {m : ℕ} {k R : Type u}

/-- 定理D.3 の i 番目の演算の唯一の係数に対応する構成6.4 の変数。 -/
def variableOf (i : Fin m) : ChartVariable (chart.{u} m) :=
  .inr ⟨.inl (ULift.up i), 0, fun _ => 0⟩

/-- 定理D.3 の一列チャートで、指定生成元の座標はすべて固定されている。 -/
theorem unselected_empty (m : ℕ) : IsEmpty (MarkingCoordinate (chart.{u} m)) :=
  ⟨fun ⟨_, _, j, h⟩ => h ⟨j, rfl⟩⟩

/-- 定理D.3 のチャート変数と原始演算の添字の対応。 -/
def variableEquiv (m : ℕ) : ChartVariable (chart.{u} m) ≃ Fin m where
  toFun
    | .inl z => ((unselected_empty m).false z).elim
    | .inr ⟨.inl f, _, _⟩ => f.down
    | .inr ⟨.inr q, _, _⟩ => PEmpty.elim q
  invFun := variableOf
  left_inv z := by
    obtain (z | ⟨(i | q), j, b⟩) := z
    · exact ((unselected_empty m).false z).elim
    · exact congrArg (fun y => Sum.inr (Sigma.mk (Sum.inl i) y)) (Subsingleton.elim _ _)
    · exact PEmpty.elim q
  right_inv _ := rfl

/-- 定理D.3 の i 番目の演算からチャート変数へ戻る。 -/
theorem variableEquiv_symm (i : Fin m) : (variableEquiv.{u} m).symm i = variableOf i := rfl

/-- 定理D.3 でチャートの変数に値を代入したときの係数。 -/
theorem scalar_assignment (k : Type u) [CommRing k] [CommRing R] [Algebra k R]
    (v : ChartVariable (chart m) → R) (i : Fin m) :
    scalar (dataOfAssignment k (chart m) v).realization
      (dataOfAssignment k (chart m) v).carrierBasis i = v (variableOf i) :=
  congrFun (coordinates_dataOfAssignment k (chart m) v) (variableOf i)

end SHIGURE.Diagnostic.Line
