import Formal.SHIGURE.Part5.Transport.ProtocolBaseTensor
import Formal.SHIGURE.Part5.Transport.ProtocolBaseComposition

/-!
# 構成14.10b　加群の標準同型と残る印・観測

## Implementation notes

係数拡張関手の恒等・合成の標準同型に純テンソルの式を代入する。
二段の変更においても成分を取り出す順序に依存しない。
-/

open CategoryTheory
open scoped TensorProduct
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Tensor
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (b : R →+* S)
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] (j : L ⥤q V)
    {O : Paths V ⥤ ModuleCat.{u} R}

/-- 恒等の係数変更を取り除いた後に同じ観測値が残る。 -/
theorem value_id (x : Step O (points R)) (a : Paths L) :
    (ModuleCat.extendScalarsId R).hom.app (O.obj ((paths j).obj a))
      ((send _ (mark (RingHom.id R)) (x.keep j)).value a) = x.value ((paths j).obj a) :=
  (compare_keep (ModuleCat.extendScalarsId R) (mark (RingHom.id R))
    (𝟙 (points R)) mark_id j x a).2.2

/-- 直接の変更と二段の変更で残る指定元と観測値を同じ標準同型で比較する。 -/
theorem mark_value_comp (c : S →+* T) (x : Step O (points R)) (a : Paths L) :
    let δ := ModuleCat.extendScalarsComp b c
    let t := send _ (mark (c.comp b)) (x.keep j)
    let t' := (send _ (mark c) (send _ (mark b) x)).keep j
    δ.hom.app (x.src.left.obj ((paths j).obj a)) (t.mark a) = t'.mark a ∧
    δ.hom.app (O.obj ((paths j).obj a)) (t.value a) = t'.value a :=
  (compare_keep (ModuleCat.extendScalarsComp b c) (mark (c.comp b))
    (twice _ (mark b) _ (mark c)) (mark_comp b c) j x a).2

end SHIGURE.Transport.Execution.Marked.Change.Tensor
