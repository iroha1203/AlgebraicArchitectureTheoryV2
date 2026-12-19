import Formal.SHIGURE.Part5.Transport.MateFree
import Formal.SHIGURE.Part5.Transport.MateFreeAdj
import Formal.SHIGURE.Part5.Transport.MateFormula
import Formal.SHIGURE.Part5.Transport.MixedCanonical

/-!
# 例15.2a　自由代数と係数変更の比較

## Implementation notes

解釈は加群構造を取る忘却、係数は環射 b に沿う。命題14.6c と同じ右随伴の交換から二つの合成随伴の標準同型を作り、定理15.2 の mate を取る。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a の二つの順方向の合成を結ぶ命題14.6c の標準比較。 -/
def sigma : extend R ⋙ change b ≅ ModuleCat.extendScalars b ⋙ extend S :=
  Multilinear.Mixed.canonical ((adj R).comp (changeAdj b))
    ((ModuleCat.extendRestrictScalarsAdj b).comp (adj S)) (square b)

/-- 例15.2a の mate。係数制限とテンソル代数の順序を変える。 -/
def alpha :
    ModuleCat.restrictScalars b ⋙ extend R ⟶ extend S ⋙ restrict b :=
  generated (ModuleCat.extendRestrictScalarsAdj b) (changeAdj b) (sigma b)

/-- 例15.2a の比較の成分を二つの随伴と順方向の標準同型で計算する。 -/
theorem alpha_app (X : ModuleCat.{u} S) :
    (alpha b).app X =
      (changeAdj b).unit.app (tensor ((ModuleCat.restrictScalars b).obj X)) ≫
      (restrict b).map ((sigma b).hom.app ((ModuleCat.restrictScalars b).obj X)) ≫
      (restrict b).map ((extend S).map ((ModuleCat.extendRestrictScalarsAdj b).counit.app X)) :=
  generated_app _ _ _ _

end SHIGURE.Transport.Beck.Free
