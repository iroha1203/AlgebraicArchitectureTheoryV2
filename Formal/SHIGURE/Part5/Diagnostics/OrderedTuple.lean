import Formal.SHIGURE.Part5.Diagnostics.OrderedFormula
import Formal.SHIGURE.Part5.Diagnostics.OrderedWitness

/-!
# 構成16.2a　完全対応で移送する原始記録

## Implementation notes

原始事実、観測入力、Law の入力、関係式を満たす拡大代入を組にする。最後の代入の先頭に値を置けば存在量化の具体的な入力も残せる。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)}
  (e : X ≅ Y) (q : X.obj.lang.P.signature.Quantity) (l : X.obj.lang.P.laws.LawName)
  {Γ : List X.obj.lang.P.signature.SortType} (p : Formula X.obj.lang.P.signature Γ)

/-- 構成16.2a の原始記録の一例。設定14.1 の事実はグラフ・関係・部分操作を含む。 -/
abbrev Tuple (A : Total K (native I)) (a : A.obj.lang.P.signature.Quantity)
    (i : A.obj.lang.P.laws.LawName) {Δ : List A.obj.lang.P.signature.SortType}
    (f : Formula A.obj.lang.P.signature Δ) :=
  EvaluationAtom A.obj.model.obj ×
    Assignment A.obj.model.obj.carrier (A.obj.lang.P.signature.quantityArity a).inputs ×
    Assignment A.obj.model.obj.carrier (A.obj.lang.P.laws.statement i).context ×
    {z : Assignment A.obj.model.obj.carrier Δ // f.Holds A.obj.model.obj z}

/-- 構成16.2a の記録全体の同時移送。構成14.4 の一つの完全対応から全成分を作る。 -/
def tupleEquiv :
    Tuple X q l p ≃ Tuple Y (e.hom.map.lang.names.onQuantity q) (e.hom.map.lang.laws l)
      (e.hom.map.lang.names.formula p) :=
  let d := (Total.underlying K (native I)).mapIso e
  let n := e.hom.map.lang.names
  (Rename.facts e).prodCongr
    ((inputsEquiv d (congrArg Arity.inputs (n.quantityArity q))).prodCongr
      ((inputsEquiv d (congrArg Law.context (e.hom.map.lang.written l))).prodCongr
        (Equiv.subtypeEquiv (inputsEquiv d (Γ := Γ) rfl)
          (fun z => (Native.formula_iff d p z).symm))))

/-- 構成16.2a の事実の射影は定理14.5 の名前替えを返す。 -/
theorem tupleEquiv_fact (a : Tuple X q l p) :
    (tupleEquiv e q l p a).1 = Rename.facts e a.1 := rfl

/-- 構成16.2a の量の値は同じ完全対応の底の同型で運ばれる。 -/
theorem tupleEquiv_observe (a : Tuple X q l p) :
    Native.observe Y (e.hom.map.lang.names.onQuantity q) (tupleEquiv e q l p a).2.1 =
      Base.pointEquiv ((Total.projection K (native I)).mapIso e) (Native.observe X q a.2.1) :=
  Native.observe_map e.hom q a.2.1

/-- 構成16.2a の Law のどちらの側を指定しても入力における真偽は同じ。 -/
theorem tupleEquiv_law (a : Tuple X q l p) (side : LawSide) :
    (side.formula (Y.obj.lang.P.laws.statement (e.hom.map.lang.laws l))).Holds
        Y.obj.model.obj (tupleEquiv e q l p a).2.2.1 ↔
      (side.formula (X.obj.lang.P.laws.statement l)).Holds X.obj.model.obj a.2.2.1 :=
  named_law_side_iff ((Total.underlying K (native I)).mapIso e) l side a.2.2.1

/-- 構成16.2a の関係を満たす入力は拡大した代入として全部移る。 -/
theorem tupleEquiv_assignment (a : Tuple X q l p) :
    (tupleEquiv e q l p a).2.2.2.val = Native.mapInputs e.hom.map a.2.2.2.val rfl := rfl

end SHIGURE.Diagnostic.Refinement
