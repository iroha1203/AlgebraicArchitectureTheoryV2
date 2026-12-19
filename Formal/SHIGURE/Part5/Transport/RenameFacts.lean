import Formal.SHIGURE.Part5.Transport.RenameBase
import Formal.SHIGURE.Part5.Transport.RecordComparison

/-!
# 例14.7　名前・入力・グラフの全単射と合成

## Implementation notes

第1章の評価事実には操作の出力と入力の組を両方とも含める。
構成14.4 の全体圏で計算すると、宣言自体を動かす完全対応でも
指定された観測と全ての操作グラフに同じ写像が作用する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact.Rename

variable {I : Type u} {K : I → Type u} {a b c : Base K}
  {X Y Z : Total K (native I)}

/-- 宣言の名前を動かす完全対応は、原始宣言の全単射を定める。 -/
def declarations {v w : Vocabulary I} (e : v ≅ w) : Declaration v.P ≃ Declaration w.P where
  toFun := declaration e.hom
  invFun := declaration e.inv
  left_inv d := by
    rw [← declaration_comp,e.hom_inv_id]
    exact Vocabulary.rename_id d
  right_inv d := by
    rw [← declaration_comp,e.inv_hom_id]
    exact Vocabulary.rename_id d

/-- 宣言の合成も名前の合成と一致する。 -/
theorem declarations_comp {v w z : Vocabulary I} (e : v ≅ w) (f : w ≅ z) (d : Declaration v.P) :
    declarations (e ≪≫ f) d = declarations f (declarations e d) :=
  declaration_comp e.hom f.hom d

/-- 完全な名前対応は全ての評価 Atom の全単射を誘導する。 -/
def facts (e : X ≅ Y) : EvaluationAtom X.obj.model.obj ≃ EvaluationAtom Y.obj.model.obj :=
  ((Native.facts I).mapIso ((Total.underlying K (native I)).mapIso e)).toEquiv

/-- 名前の置換は構成14.4 の入力・値の写像を使用する。 -/
theorem facts_apply (e : X ≅ Y) (t : EvaluationAtom X.obj.model.obj) :
    facts e t = Native.mapFact e.hom.map t := rfl

/-- 指定された事実には指定した名前の写像が作用する。 -/
theorem selected (e : X ≅ Y) (j : X.base.lang.Index) :
    facts e (X.atom j) = Y.atom (e.hom.base.lang.index j) := e.hom.facts j

/-- 対応先での宣言名も同じ対応のもとで変わる。 -/
theorem label (e : X ≅ Y) (t : EvaluationAtom X.obj.model.obj) :
    Declaration.ofFact (P := Y.obj.lang.P) (facts e t) =
      declaration e.hom.map.lang (Declaration.ofFact t) := Native.facts_label _ _

/-- 操作のグラフの名前・入力・出力を同じ対応で送る。 -/
theorem graph (e : X ≅ Y) (o : X.obj.lang.P.signature.Total)
    (xs : Assignment X.obj.model.obj.carrier (X.obj.lang.P.signature.totalArity o).inputs) :
    let f := e.hom.map
    let n := f.lang.names
    let ys := Native.mapInputs f xs (congrArg Arity.inputs (n.totalArity o))
    facts e (.total o xs (X.obj.model.obj.total o xs) rfl) =
      .total (n.onTotal o) ys (Y.obj.model.obj.total (n.onTotal o) ys) rfl := by
  intro f n ys
  have eval : ∀ (z) (h : Y.obj.model.obj.total (n.onTotal o) ys = z),
      EvaluationAtom.total (A := Y.obj.model.obj) (n.onTotal o) ys z h =
        .total (n.onTotal o) ys (Y.obj.model.obj.total (n.onTotal o) ys) rfl := by
    intro z h
    cases h
    rfl
  exact eval _ _

/-- 二つの名前替えを続けると各 Atom に合成した対応が作用する。 -/
theorem facts_comp (e : X ≅ Y) (f : Y ≅ Z) (t : EvaluationAtom X.obj.model.obj) :
    facts (e ≪≫ f) t = facts f (facts e t) := Native.mapFact_comp e.hom.map f.hom.map t

/-- 任意の全単射を構成14.4の完全輸送に渡した結果を指定事実で計算する。 -/
theorem apply_name (X : Total K (native I)) {J : Type u} (σ : X.base.lang.Index ≃ J)
    (j : X.base.lang.Index) :
    let t := Native.canonical X (iso X.base σ)
    facts t.lift (X.atom j) = t.target.atom (σ j) :=
  selected (Native.canonical X (iso X.base σ)).lift j

end SHIGURE.Transport.Exact.Rename
