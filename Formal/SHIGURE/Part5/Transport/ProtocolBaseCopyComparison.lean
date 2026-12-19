import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyProtocol
import Formal.SHIGURE.Part5.Transport.ProtocolBaseCopyComp
import Formal.SHIGURE.Part5.Transport.ProtocolBaseComposition

/-!
# 構成14.10b　層の標準同型と残る印・観測

## Implementation notes

テストの単位と合成を層の標準比較に沿って読み直す。
辺の制限ではこうした比較の指定頂点での成分を取る。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {U : Over X} {W : Over Y} {H : Over Z}
    (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U)
variable {V L : Type v} [Quiver.{v} V] [Quiver.{v} L] (j : L ⥤q V)
    {O : Paths V ⥤ ZariskiSheaf X}

/-- 恒等係数変更の比較の下で、観測値は同じ切断に戻る。 -/
theorem value_id (x : Step O (sections U)) (a : Paths L) :
    (sections U).map ((Scheme.zariskiTopology.overMapPullbackId (Type u) X).hom.app
      (O.obj ((paths j).obj a))) ((send _ (mark (𝟙 X) ((Over.mapId X).hom.app U))
        (x.keep j)).value a) = x.value ((paths j).obj a) :=
  (compare_keep (Scheme.zariskiTopology.overMapPullbackId (Type u) X)
    (mark (𝟙 X) ((Over.mapId X).hom.app U)) (𝟙 (sections U)) mark_id j x a).2.2

/-- 相対テストを二度変えた後に残る印と観測の切断は、標準比較で直接の逆像になる。 -/
theorem mark_value_comp (k : Z ⟶ Y) (l : (Over.map k).obj H ⟶ W)
    (x : Step O (sections U)) (a : Paths L) :
    let δ := Scheme.zariskiTopology.overMapPullbackComp (Type u) k f
    let t := send _ (mark k l) (send _ (mark f g) (x.keep j))
    let t' := (send _ (mark (k ≫ f) (composite f g k l)) x).keep j
    (sections H).map (δ.hom.app (x.src.left.obj ((paths j).obj a))) (t.mark a) = t'.mark a ∧
    (sections H).map (δ.hom.app (O.obj ((paths j).obj a))) (t.value a) = t'.value a :=
  (compare_keep (Scheme.zariskiTopology.overMapPullbackComp (Type u) k f)
    (twice _ (mark f g) _ (mark k l)) (mark (k ≫ f) (composite f g k l))
    (mark_comp f g k l) j x a).2

end SHIGURE.Transport.Execution.Marked.Change.Copy
