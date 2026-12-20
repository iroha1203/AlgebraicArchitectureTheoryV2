import Formal.SHIGURE.Part2.Quotient.FreeFramePullback
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# 構成D.7・16.31　自由な加群層の自己射と特性多項式

## Implementation notes

第6章のフレームの各列と同じ標準切断で行列表示をとる。一般の原始操作は
可逆とは限らないため、自己同型群だけを使うと特性多項式の対象が不足する。
切断での評価と基底変換をモノイド準同型として合成して積の向きも固定する。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable (X : Scheme.{u}) (n : ℕ)

/-- 構成D.7 の自由な加群層の任意の自己射の大域行列。 -/
def mat : End (Marked.freeModuleSheaf X n) →* Matrix (Fin n) (Fin n) Γ(X, ⊤) := by
  let F := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  let e := SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
  exact LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp
    (e.conjRingEquiv.toMonoidHom.comp
      ((ModuleCat.endRingEquiv (F.obj (Marked.freeModuleSheaf X n))).toMonoidHom.comp
        (F.mapEnd _)))

/-- 構成16.31 の入力行列を指定した標準切断で計算する。 -/
theorem mat_apply (f : End (Marked.freeModuleSheaf X n)) (i j : Fin n) :
    mat X n f i j = SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n
      (f.val.app (op ⊤)
        ((SchemeDescent.freeModuleSheafSectionsEquiv X ⊤ n).symm (Pi.single j 1))) i := rfl

/-- 式 (6.4) のフレームの行列を同じ表示で得る。 -/
theorem mat_aut (g : Aut (Marked.freeModuleSheaf X n)) :
    mat X n g.hom = (freeSheafAutomorphismMulEquiv X n g).val := rfl

/-- 構成D.7 の局所表示に使うモニック多項式。 -/
def freeChar (f : End (Marked.freeModuleSheaf X n)) := (mat X n f).charpoly

/-- 構成D.7 の自由表示での特性多項式を、標準基底の行列で計算する。 -/
theorem freeChar_eq (f : End (Marked.freeModuleSheaf X n)) :
    freeChar X n f = (mat X n f).charpoly := rfl

/-- 構成D.7 の自由表示でのモニック性は一般の可換環で成立する。 -/
theorem freeChar_monic (f : End (Marked.freeModuleSheaf X n)) :
    (freeChar X n f).Monic := Matrix.charpoly_monic _

/-- 構成D.7 の階数零の場合の積の因子は常に 1。 -/
theorem freeChar_empty (f : End (Marked.freeModuleSheaf X 0)) :
    freeChar X 0 f = 1 := Matrix.charpoly_isEmpty

end SHIGURE.Diagnostic.Spectral
