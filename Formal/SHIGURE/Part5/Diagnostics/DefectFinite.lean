import Formal.SHIGURE.Part5.Diagnostics.LawSum
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonLabels
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 定理16.3　生成した診断コホモロジーの有限次元性

## Implementation notes

定義16.1 の有限なセルとラベルからコチェインの有限生成性を得る。体係数では閉元の部分空間とその商にも降りる。
-/

open CategoryTheory HomologicalComplex
universe u v w y z r t
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (k : Type r) [Field k]

/-- 定理16.3 の有限次元性。本文の体係数のもとで各次数ごとに比較に使える。 -/
theorem finite_homology {A : CochainComplex (ModuleCat.{y} k) ℤ} (i : ℤ)
    (h : FiniteDimensional k (A.X i)) : FiniteDimensional k (A.homology i) :=
  Module.Finite.of_surjective (classOf A i) (classOf_surjective A i)

/-- 定理16.3 の仮定は定義16.1 の任意の入力の各次数で成立する。 -/
theorem finite_H (i : ℤ) : FiniteDimensional k (P.H k i) :=
  finite_homology k i (P.finite_X k i)

/-- 定理16.3 のラベル部分族も全次数で有限次元。単独のラベルに対しては一元集合を取る。 -/
theorem finite_labels_H (B : Set (Label D.value)) (i : ℤ) :
    FiniteDimensional k ((P.labelsComplex k B).homology i) := by
  letI := P.finite_labels
  exact finite_homology k i (Family.finite_complex_X (fun b : B => P.visible b.val) k i)

end SHIGURE.Diagnostic.Input
