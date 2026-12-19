import Formal.SHIGURE.Part5.Operations.PrimitiveBasis
import Mathlib.LinearAlgebra.Basis.Defs
import Formal.SHIGURE.Part5.Operations.PrimitiveLabel

/-!
# 構成16.28　関係成分からラベルへの整数比較

## Implementation notes

関係がラベルを保つとき、同じラベルの異なる関係成分は区別したまま読み出す。関係完全性を前提にすると、異なる成分が同じ座標に写る場合を扱えない。
-/

open Module
open scoped Classical
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable {S L : Type u} {W : L → Type v} (D : ReadingData S L W)
    (R : L × S → L × S → Prop)

/-- 構成16.28 の実操作の基底。構成16.12 の関係成分を添字に取る。 -/
def componentBasis : Basis (Quot R) ℤ (Moves R) :=
  Basis.ofRepr (componentEquiv R)

/-- 構成16.28 の成分基底は代表である原始操作に対応する。 -/
theorem componentBasis_mk (p : L × S) :
    componentBasis R (Quot.mk R p) = step R p :=
  Basis.apply_eq_iff.mpr (componentEquiv_step R p)

/-- 構成16.28 の成分基底での読取射。構成16.12 のラベル保存 h だけを使う。 -/
theorem readout_componentBasis (h : Preserves D R) (c : Quot R) (a : Label D.value) :
    readout D R h (componentBasis R c) a = if a = componentLabel D R h c then 1 else 0 := by
  refine Quot.inductionOn c fun p => ?_
  rw [componentBasis_mk, componentLabel_mk, readout_step]

end SHIGURE.Diagnostic.Operation
