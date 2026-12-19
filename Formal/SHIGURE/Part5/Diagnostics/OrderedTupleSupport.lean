import Formal.SHIGURE.Part5.Diagnostics.OrderedTuple

/-!
# 構成16.2a　原始記録の参照集合と評価

## Implementation notes

事実・量・Law の宣言を入れ、さらに関係式の自由文脈と式中の参照を加える。量の引数の型と Law の文脈も第3章の閉包に入る。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact SHIGURE.DeclarationContext
universe u w x y z
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)}
  (e : X ≅ Y) (q : X.obj.lang.P.signature.Quantity) (l : X.obj.lang.P.laws.LawName)
  {Γ : List X.obj.lang.P.signature.SortType} (p : Formula X.obj.lang.P.signature Γ)

/-- 構成16.2a の原始記録に必要な宣言。 -/
def tupleRefs (a : Tuple X q l p) : Set (Declaration X.obj.lang.P) :=
  insert (Declaration.ofFact a.1) (insert (.quantity q)
    (insert (.law l) (Declaration.formulaSupport p)))

/-- 構成16.2a の原始記録の移送で宣言の像を取る式。
事実に定理14.5 を、式に `move_formulaSupport` を適用する。 -/
theorem tupleRefs_map (a : Tuple X q l p) :
    tupleRefs (e.hom.map.lang.names.onQuantity q) (e.hom.map.lang.laws l)
        (e.hom.map.lang.names.formula p) (tupleEquiv e q l p a) =
      Exact.declarations (voc e) '' tupleRefs q l p a := by
  rw [tupleRefs, tupleRefs, tupleEquiv_fact, Rename.label, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_insert_eq, move_formulaSupport]
  rfl

variable {S : Type w} (rows : S → Tuple X q l p)

/-- 構成16.2a で Law の前件と結論をともに記録した指定評価。 -/
def tupleData : ReadingData S (ULift.{w} Bool) (fun _ => Prop) where
  Expr _ := LawSide
  expr b := if b.down then .conclusion else .input
  eval _ side s :=
    (side.formula (X.obj.lang.P.laws.statement l)).Holds X.obj.model.obj (rows s).2.2.1

/-- 構成16.2a の共通の Law 値を構成14.4 の実現同型で同定する。 -/
theorem tupleData_map (i : ULift.{w} Bool) (s : S) :
    (tupleData (e.hom.map.lang.names.onQuantity q) (e.hom.map.lang.laws l)
        (e.hom.map.lang.names.formula p) (tupleEquiv e q l p ∘ rows)).value i s =
      (tupleData q l p rows).value i s :=
  propext (tupleEquiv_law e q l p (rows s) (if i.down then .conclusion else .input))

end SHIGURE.Diagnostic.Refinement
