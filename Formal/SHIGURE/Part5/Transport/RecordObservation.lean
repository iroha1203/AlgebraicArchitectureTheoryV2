import Formal.SHIGURE.Part5.Transport.RecordProjections
import Formal.SHIGURE.Part5.Transport.ModeObservation

/-!
# 命題14.6　原始評価で読んだ標準比較

## Implementation notes

実現の各テストでの読み取りを固定し、比較を観測付き実現の射として取り出す。
これにより入力、出力、指定事実に別々の写像を選ぶ余地がない。
-/

open CategoryTheory
universe u v w z i j r l
noncomputable section
namespace SHIGURE.Transport.Exact.Record

variable {E : Type u} {B : Type v} [Category.{w} E] [Category.{z} B]
  {p : E ⥤ B} {J : Type i} [Category.{j} J] {W : Witnesses.{_,_,r} (Diagram p J)}
  {I : Type l} {K : I → Type l} (X : W.Elements) {b c : B}
  {d : X.fst.base ≅ b} {f : b ≅ c}
  (F : FiberLift p d) (G : FiberLift p f) (H : FiberLift p (d ≪≫ f))
  (k : J) (R : E ⥤ Total K (native I))

/-- 二段の輸送と直接の輸送を、指定事実と量の値を含むテストで比較する。 -/
def readComparison :
    R.obj (G.obj (F.obj (X.fst.data.obj k))).val ⟶ R.obj (H.obj (X.fst.data.obj k)).val :=
  (observe W k R).map (((lift W F).comparison (lift W G) (lift W H)).hom.app (atBase X)).val

/-- 比較で送った量は、二段の標準射を戻して直接の標準射で送った値を持つ。 -/
theorem quantity_comparison :
    let A := R.obj (G.obj (F.obj (X.fst.data.obj k))).val
    let D := R.obj (H.obj (X.fst.data.obj k)).val
    let m := readComparison X F G H k R
    let n := (R.mapIso (G.iso (F.obj (X.fst.data.obj k)))).inv ≫
      (R.mapIso (F.iso (X.fst.data.obj k))).inv ≫ (R.mapIso (H.iso (X.fst.data.obj k))).hom
    ∀ (q : A.obj.lang.P.signature.Quantity)
      (x : Assignment A.obj.model.obj.carrier (A.obj.lang.P.signature.quantityArity q).inputs),
      Native.observe D (m.map.lang.names.onQuantity q)
        (Native.mapInputs m.map x (congrArg Arity.inputs (m.map.lang.names.quantityArity q))) =
        Base.point n.base (Native.observe A q x) := by
  intro A D m n q x
  have h : m = n := observe_comparison X F G H k R
  exact (Native.observe_map m q x).trans
    (congrArg (fun a : A ⟶ D => Base.point a.base (Native.observe A q x)) h)

/-- 同じ比較が指定した全ての原始評価事実を運ぶ。 -/
theorem fact_comparison :
    let A := R.obj (G.obj (F.obj (X.fst.data.obj k))).val
    let D := R.obj (H.obj (X.fst.data.obj k)).val
    let m := readComparison X F G H k R
    ∀ t : A.base.lang.Index,
      Native.mapFact m.map (A.atom t) = D.atom (m.base.lang.index t) :=
  fun t => (readComparison X F G H k R).facts t

end SHIGURE.Transport.Exact.Record
