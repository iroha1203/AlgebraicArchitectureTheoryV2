import Formal.SHIGURE.Part5.Diagnostics.OrderedRows

/-!
# 構成16.2a　完全な名前替えと各位置での評価

## Implementation notes

設定14.1 の入力や証人が同じ行に繰り返し現れる場合も、指定位置 `j` で評価する。
量や Law の名前だけで行を検索すると、どの入力を使うか決まらないためである。
位置の指定から得る型の等式で両側の入力を読み出し、移送先の任意の行における評価を
`rowEquiv` の逆による引き戻しと照合する。量の値は構成14.4 の底の同型で元の値域に戻す。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact
universe u w y
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {K : I → Type u} {X Y : Total K (native I)} (e : X ≅ Y)

/-- 構成16.2a の `Slot.reindex` の事実成分。構成14.4 の同型から定理14.5 の
原始事実の全単射を得る。 -/
theorem Slot.reindex_fact (f : EvaluationAtom X.obj.model.obj) :
    (Slot.fact (A := X)).reindex e f = Rename.facts e f := rfl

/-- 構成16.2a の `Slot.reindex` の入力成分。設定14.1 の指定文脈を構成14.4 の
同型で運ぶと、各入力には同じ実現の担体写像が作用する。 -/
theorem Slot.reindex_args (Γ : List X.obj.lang.P.signature.SortType)
    (z : Assignment X.obj.model.obj.carrier Γ) :
    (Slot.args (A := X) Γ).reindex e z = Native.mapInputs e.hom.map z rfl := rfl

/-- 構成16.2a の `Slot.reindex` の量成分。設定14.1 の量と指定入力について
構成14.4 の射の観測との可換性を用いる。 -/
theorem Slot.reindex_observe (q : X.obj.lang.P.signature.Quantity)
    (z : (Slot.quantity (A := X) q).Value) :
    Native.observe Y (e.hom.map.lang.names.onQuantity q) ((Slot.quantity q).reindex e z) =
      Base.pointEquiv ((Total.projection K (native I)).mapIso e) (Native.observe X q z) :=
  Native.observe_map e.hom q z

/-- 構成16.2a の `Slot.reindex` の Law 成分。定義16.1 で指定した評価の側と
入力について、構成14.4 の同型から式の保存と反映を得る。 -/
theorem Slot.reindex_law (l : X.obj.lang.P.laws.LawName) (side : LawSide)
    (z : (Slot.law (A := X) l).Value) :
    (side.formula (Y.obj.lang.P.laws.statement (e.hom.map.lang.laws l))).Holds
        Y.obj.model.obj ((Slot.law l).reindex e z) ↔
      (side.formula (X.obj.lang.P.laws.statement l)).Holds X.obj.model.obj z :=
  named_law_side_iff ((Total.underlying K (native I)).mapIso e) l side z

/-- 構成16.2a の `Slot.reindex` の証人成分。設定14.1 の式を満たす代入を
構成14.4 の同型で運ぶと、拡大した文脈でも代入全体が移る。 -/
theorem Slot.reindex_evidence {Γ : List X.obj.lang.P.signature.SortType}
    (p : Formula X.obj.lang.P.signature Γ)
    (z : {z : Assignment X.obj.model.obj.carrier Γ // p.Holds X.obj.model.obj z}) :
    ((Slot.evidence p).reindex e z).val = Native.mapInputs e.hom.map z.val rfl := rfl

variable {S : Type w} {J : S → Type y} (k : ∀ s, J s → Slot X) (s : S) (j : J s)

/-- 構成16.2a の `rowEquiv` と指定位置の照合。設定14.1 の記録の種類を示す
`h` だけで両側の入力型が定まり、往復の一致は成分の全単射から従う。 -/
theorem rowEquiv_symm_cast (a : Slot X) (h : k s j = a) (v : Entries (moveSlots e k) s) :
    a.reindex e (cast (congrArg Slot.Value h) ((rowEquiv e k s).symm v j)) =
      cast (congrArg (fun b => (b.move e).Value) h) (v j) := by
  cases h
  exact ((k s j).reindex e).apply_symm_apply (v j)

/-- 構成16.2a の原始観測の引き戻し。`h` は位置 `j` が設定14.1 の量の指定入力を持つことを示す。
値の同定には構成14.4 の同型の逆を使う。 -/
theorem rowEquiv_symm_observe (q : X.obj.lang.P.signature.Quantity) (h : k s j = .quantity q)
    (v : Entries (moveSlots e k) s) :
    (Base.pointEquiv ((Total.projection K (native I)).mapIso e)).symm
        (Native.observe Y (e.hom.map.lang.names.onQuantity q)
          (cast (congrArg (fun b => (b.move e).Value) h) (v j))) =
      Native.observe X q (cast (congrArg Slot.Value h) ((rowEquiv e k s).symm v j)) := by
  rw [← rowEquiv_symm_cast e k s j _ h v, Slot.reindex_observe, Equiv.symm_apply_apply]

/-- 構成16.2a の Law 評価の引き戻し。`h` は位置 `j` が設定14.1 の Law 入力を持つことを示す。
定義16.1 で指定する式を Law の両側から選び、構成14.4 の同型で名前を移した後の評価を計算する。 -/
theorem rowEquiv_symm_law (l : X.obj.lang.P.laws.LawName) (h : k s j = .law l) (side : LawSide)
    (v : Entries (moveSlots e k) s) :
    (side.formula (Y.obj.lang.P.laws.statement (e.hom.map.lang.laws l))).Holds
        Y.obj.model.obj (cast (congrArg (fun b => (b.move e).Value) h) (v j)) =
      (side.formula (X.obj.lang.P.laws.statement l)).Holds X.obj.model.obj
        (cast (congrArg Slot.Value h) ((rowEquiv e k s).symm v j)) := by
  rw [← rowEquiv_symm_cast e k s j _ h v]
  exact propext (Slot.reindex_law e l side _)

end SHIGURE.Diagnostic.Refinement
