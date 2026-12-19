import Formal.SHIGURE.Part5.Transport.MateGenerator
import Formal.SHIGURE.Part5.Transport.MixedExample

/-!
# 定理15.2　有理数モデルでの生成比較

## Implementation notes

定数 1 を保つ自己解釈に対して、比較の後に構成14.6b の余単位を使って葉の値を読む。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
noncomputable section
namespace SHIGURE.Transport.Beck.Rational
open Multilinear Multilinear.Constant Multilinear.Mixed.Example

/-- 元の値を有理数として読み戻す。 -/
theorem value (x : ℚ) :
    ((Relative.adjunction same allowed ℚ).counit.app original).hom.onSort false
      (((deltaMap same allowed allowed rational).app ((modelPullback same ℚ).obj original)).hom.onSort
        false (Relative.image same
          ((restriction integers rational allowed).obj ((modelPullback same ℚ).obj original))
          false x)) = x := by
  have h := delta_generator same allowed allowed rational ((modelPullback same ℚ).obj original)
    false x
  exact (congrArg (fun y => ((Relative.adjunction same allowed ℚ).counit.app original).hom.onSort
    false y) h).trans (Relative.counit_apply same allowed original false x)

/-- 比較の結果を零写像に置き換えることはできない。 -/
theorem nonzero :
    ((deltaMap same allowed allowed rational).app ((modelPullback same ℚ).obj original)).hom.onSort
      false (Relative.image same
        ((restriction integers rational allowed).obj ((modelPullback same ℚ).obj original))
        false (1 : ℚ)) ≠ 0 := by
  intro h
  have e := value 1
  rw [h, map_zero] at e
  exact (zero_ne_one : (0 : ℚ) ≠ 1) e

end SHIGURE.Transport.Beck.Rational
