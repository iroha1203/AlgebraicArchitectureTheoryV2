import Formal.SHIGURE.Part5.Diagnostics.OrderedRowData
import Formal.SHIGURE.Part5.Diagnostics.OrderedSlotEval

/-!
# 構成16.2a　有限個の Law 入力からの評価

## Implementation notes

評価族の各成分が読む Law とその入力位置を各行で指定する。量の宣言を要求せず、前件だけを指定する場合も含む。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)} (e : X ≅ Y)
  {S L : Type w} {J : S → Type y} (k : ∀ s, J s → Slot X)
  (j : L → ∀ s, J s) (l : L → S → X.obj.lang.P.laws.LawName)
  (h : ∀ i s, k s (j i s) = .law (l i s))

/-- 構成16.2a の原始入力における Law 評価。位置の指定は同じ行を複数回参照できる。 -/
def rowLaw (i : L) (side : LawSide) (s : S) (v : Entries k s) : Prop :=
  (side.formula (X.obj.lang.P.laws.statement (l i s))).Holds X.obj.model.obj
    (cast (congrArg Slot.Value (h i s)) (v (j i s)))

/-- 構成16.2a の実現同型に沿って名前と入力を移した後に評価する。 -/
def movedLaw (i : L) (side : LawSide) (s : S) (v : Entries (moveSlots e k) s) : Prop :=
  (side.formula (Y.obj.lang.P.laws.statement (e.hom.map.lang.laws (l i s)))).Holds
    Y.obj.model.obj (cast (congrArg (fun b => (b.move e).Value) (h i s)) (v (j i s)))

/-- 構成16.2a の `rows_compare` と `mate_rows_compare` における引き戻しを
移動先での実評価に置き換える式。指定した Law を両側で同じ向きに評価する。 -/
theorem movedLaw_eq :
    movedLaw e k j l h = fun i side => moveRead e k (rowLaw k j l h i side) :=
  funext fun i => funext fun side => funext fun s => funext fun v =>
    rowEquiv_symm_law e k s (j i s) (l i s) (h i s) side v

/-- 構成16.2a の評価データの一致。移動先の各 Law で計算し直した値を使う。 -/
theorem rowLawData_eq (rows : ∀ s, Entries k s) (side : L → LawSide) :
    rowData (moveSlots e k) (moveRows e k rows) side (movedLaw e k j l h) =
      rowData k rows side (rowLaw k j l h) := by
  rw [movedLaw_eq, moveData_eq]

end SHIGURE.Diagnostic.Refinement
