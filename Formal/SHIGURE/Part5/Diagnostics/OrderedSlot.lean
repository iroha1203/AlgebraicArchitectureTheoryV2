import Formal.SHIGURE.Part5.Diagnostics.OrderedTuple

/-!
# 構成16.2a　行ごとに選ぶ原始記録

## Implementation notes

設定14.1 の指定を一つずつ扱う。行ごとの添字族を別に取るため、量や Law のない表示、同じ入力の反復、空の行も扱える。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)} (e : X ≅ Y)

/-- 構成16.2a の記録の一座標。宣言の追加参照には最後の選択肢を使う。 -/
inductive Slot (A : Total K (native I)) where
  /-- グラフ・関係・定義域を含む原始事実。 -/
  | fact
  /-- 指定された型の入力。 -/
  | args (Γ : List A.obj.lang.P.signature.SortType)
  /-- 量の観測入力。 -/
  | quantity (q : A.obj.lang.P.signature.Quantity)
  /-- 指定した Law の評価入力。 -/
  | law (l : A.obj.lang.P.laws.LawName)
  /-- 式を満たす代入。存在式では本体と拡大代入を取れる。 -/
  | evidence {Γ : List A.obj.lang.P.signature.SortType} (p : Formula A.obj.lang.P.signature Γ)
  /-- 追加で参照する原始宣言。 -/
  | extra (d : Declaration A.obj.lang.P)

/-- 構成16.2a の座標に置く入力と事実。 -/
def Slot.Value : Slot X → Type u
  | .fact => EvaluationAtom X.obj.model.obj
  | .args Γ => Assignment X.obj.model.obj.carrier Γ
  | .quantity q => Assignment X.obj.model.obj.carrier (X.obj.lang.P.signature.quantityArity q).inputs
  | .law l => Assignment X.obj.model.obj.carrier (X.obj.lang.P.laws.statement l).context
  | .evidence p => {z : Assignment X.obj.model.obj.carrier _ // p.Holds X.obj.model.obj z}
  | .extra _ => PUnit

/-- 構成16.2a の指定を同じ実現同型の名前替えに沿って運ぶ。 -/
def Slot.move : Slot X → Slot Y
  | .fact => .fact
  | .args Γ => .args (Γ.map e.hom.map.lang.names.onSort)
  | .quantity q => .quantity (e.hom.map.lang.names.onQuantity q)
  | .law l => .law (e.hom.map.lang.laws l)
  | .evidence p => .evidence (e.hom.map.lang.names.formula p)
  | .extra d => .extra (Exact.declarations (voc e) d)

/-- 構成16.2a の指定入力・事実・充足割当の全単射。 -/
def Slot.reindex : (k : Slot X) → k.Value ≃ (k.move e).Value
  | .fact => Rename.facts e
  | .args _ => inputsEquiv ((Total.underlying K (native I)).mapIso e) rfl
  | .quantity q => inputsEquiv ((Total.underlying K (native I)).mapIso e)
      (congrArg Arity.inputs (e.hom.map.lang.names.quantityArity q))
  | .law l => inputsEquiv ((Total.underlying K (native I)).mapIso e)
      (congrArg Law.context (e.hom.map.lang.written l))
  | .evidence p =>
    let d := (Total.underlying K (native I)).mapIso e
    Equiv.subtypeEquiv (inputsEquiv d rfl) (fun z => (Native.formula_iff d p z).symm)
  | .extra _ => Equiv.refl _

end SHIGURE.Diagnostic.Refinement
