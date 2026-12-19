import Formal.SHIGURE.Part2.Realizations.ZariskiModels

/-!
# 構成14.10b　複製方式の印と逆像

## Implementation notes

第4章の係数変更は相対 Zariski テストを構造射に沿って送る。
その上の切断の制限を印の輸送に使い、局所分裂表示では逆像を点ごとに計算する。
-/

open AlgebraicGeometry CategoryTheory Opposite SHIGURE.Copying
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Copy
variable {X Y Z : Scheme.{u}} {U : Over X} {W : Over Y} {H : Over Z}
    (f : Y ⟶ X) (g : (Over.map f).obj W ⟶ U)

/-- 印を取る相対テスト上の切断。 -/
def sections (U : Over X) : ZariskiSheaf X ⥤ Type u where
  obj A := A.val.obj (op U)
  map p := p.val.app (op U)

/-- 第4章で原始担体に施す係数変更。 -/
abbrev pull := Scheme.zariskiTopology.overMapPullback (Type u) f

/-- 係数変更の作用と第4章で制限した担体との一致。 -/
theorem carrier {σ : Signature.{u}} (A : SheafStructure σ (Scheme.zariskiTopology.over X))
    (s : σ.SortType) : (pull f).obj (A.carrier s) = (restrictStructure f A).carrier s := rfl

/-- 全ての層の射に自然な印の輸送。 -/
def mark : sections U ⟶ pull f ⋙ sections W where
  app A := A.val.map g.op
  naturality _ _ h := (h.val.naturality g.op).symm

/-- 局所分裂表示での印は局所定数な切断の逆像。 -/
theorem mark_constant {B : Type u} (x : LocallyConstant U.left B) :
    (mark f g).app (constantCarrier X B) x =
      x.comap ⟨g.left,g.left.continuous⟩ := rfl

/-- 任意の分裂座標における印は同じ逆像を与える。 -/
theorem mark_chart {A : ZariskiSheaf X} {B : Type u} (e : A ≅ constantCarrier X B)
    (x : (sections U).obj A) :
    (sections W).map ((pull f).map e.hom) ((mark f g).app A x) =
      (show LocallyConstant U.left B from (sections U).map e.hom x).comap
        ⟨g.left,g.left.continuous⟩ :=
  (congrFun ((mark f g).naturality e.hom) x).symm

/-- 任意の構造保存写像をそのまま新しい底で読む。 -/
theorem arrow {σ : Signature.{u}} {A B : SheafStructure σ (Scheme.zariskiTopology.over X)}
    (h : A ⟶ B) (s : σ.SortType) :
    (pull f).map (h.onSort s) = (restrictStructureMap f h).onSort s := rfl

end SHIGURE.Transport.Execution.Marked.Change.Copy
