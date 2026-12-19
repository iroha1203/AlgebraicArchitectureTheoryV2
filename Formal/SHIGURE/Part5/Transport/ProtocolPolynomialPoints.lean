import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialCarrier
import Formal.SHIGURE.Part5.Transport.ProtocolBaseStep

/-!
# 構成14.10b　全ての係数代数での印の輸送

## Implementation notes

相対テストの三角形に沿って切断を送り、合成の標準同型で読み替える。
第7章のテストごとの自然性を使い、線形性を要さず操作・観測との交換を示す。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z : Scheme.{u}}

variable {T S : Scheme.{u}} {q : T ⟶ X} {g : S ⟶ Y} (f : Y ⟶ X)
    (t : Over.mk (g ≫ f) ⟶ Over.mk q)
open Carrier

/-- 構成14.10b の印を係数変更し、新しいテストで評価する自然変換。 -/
def mark : points q ⟶ pull f ⋙ points g where
  app A := ↾fun x => modulePointPullbackOver t A.obj x ≫
    (Scheme.Modules.pullbackComp g f).inv.app A.obj
  naturality A B h := by
    ext x
    change modulePointPullbackOver t B.obj (h.app T q x) ≫ _ =
      (SheafNaturalMap.pullback f h).app S g
        (modulePointPullbackOver t A.obj x ≫ (Scheme.Modules.pullbackComp g f).inv.app A.obj)
    rw [SheafNaturalMap.naturality_over,SheafNaturalMap.pullback_app,Category.assoc,
      Iso.inv_hom_id_app,Category.comp_id]

variable {V : Type v} [Quiver.{v} V] {O : Paths V ⥤ Carrier X}

/-- 印の観測は全テストで同じ標準比較を通って移る。 -/
theorem value (x : Step O (points q)) (a : Paths V) :
    (Change.send (pull f) (mark f t) x).value a =
      modulePointPullbackOver t (O.obj a).obj (x.value a) ≫
        (Scheme.Modules.pullbackComp g f).inv.app (O.obj a).obj :=
  Change.value_send _ _ _ _

end SHIGURE.Transport.Execution.Marked.Poly
