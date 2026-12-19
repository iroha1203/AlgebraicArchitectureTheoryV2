import Formal.SHIGURE.Part5.Diagnostics.OrderedRename

/-!
# 構成16.2a　完全な名前替えによる入力の全単射と Law 値

## Implementation notes

構成14.4 の担体写像を各位置に適用する `Native.mapInputs` を往復に使う。
宣言の集合だけでは同じ sort の複数の位置や値を区別できないため、入力の全単射は
リスト上の代入で作り、宣言支持の移動は別に示す。Law の文脈の同定は語彙の射から取り出す。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

variable {I : Type u} {M N : Native I} {Γ : List M.lang.P.signature.SortType}
  {Δ : List N.lang.P.signature.SortType}

/-- 構成16.2a の入力の往復に使う補題。同型の合成が恒等射に等しい場合を
構成14.4 の `Native.mapInputs_id` に帰着する。 -/
private theorem inputs_id (f : M ⟶ M) (he : f = 𝟙 M)
    (x : Assignment M.model.obj.carrier Γ) (h : Γ.map f.lang.names.onSort = Γ) :
    Native.mapInputs f x h = x := by
  subst f
  exact Native.mapInputs_id (X := M) x h

/-- 構成16.2a の入力の往復。構成14.4 の同型と両方向の文脈の同定から従う。 -/
private theorem inputs_round (d : M ≅ N) (h : Γ.map d.hom.lang.names.onSort = Δ)
    (k : Δ.map d.inv.lang.names.onSort = Γ) (x : Assignment M.model.obj.carrier Γ) :
    Native.mapInputs d.inv (Native.mapInputs d.hom x h) k = x := by
  have h' : Γ.map (d.hom ≫ d.inv).lang.names.onSort = Γ := by
    rw [d.hom_inv_id]
    exact List.map_id _
  exact (Native.mapInputs_comp d.hom d.inv x h k h').symm.trans
    (inputs_id _ d.hom_inv_id x h')

/-- 構成16.2a の Source の入力を構成14.4 の同型で運ぶ全単射。
移動先の文脈は sort の像で、逆方向の同定は同型の往復から得る。 -/
def inputsEquiv (d : M ≅ N) (h : Γ.map d.hom.lang.names.onSort = Δ) :
    Assignment M.model.obj.carrier Γ ≃ Assignment N.model.obj.carrier Δ := by
  have k : Δ.map d.inv.lang.names.onSort = Γ := by
    rw [← h, List.map_map]
    change Γ.map (d.hom ≫ d.inv).lang.names.onSort = Γ
    rw [d.hom_inv_id]
    exact List.map_id _
  exact ⟨fun x => Native.mapInputs d.hom x h, fun y => Native.mapInputs d.inv y k,
    inputs_round d h k, inputs_round d.symm k h⟩

/-- 構成16.2a の `inputsEquiv` の順方向を構成14.4 の同じ同型・文脈で計算する。 -/
theorem inputsEquiv_apply (d : M ≅ N) (h : Γ.map d.hom.lang.names.onSort = Δ)
    (x : Assignment M.model.obj.carrier Γ) :
    inputsEquiv d h x = Native.mapInputs d.hom x h := rfl

/-- 構成16.2a の `inputsEquiv` の逆方向を、構成14.4 の逆射による文脈の同定で計算する。 -/
theorem inputsEquiv_symm_apply (d : M ≅ N) (h : Γ.map d.hom.lang.names.onSort = Δ)
    (k : Δ.map d.inv.lang.names.onSort = Γ) (y : Assignment N.model.obj.carrier Δ) :
    (inputsEquiv d h).symm y = Native.mapInputs d.inv y k := rfl

/-- 構成16.2a の共通の Law 値の照合。構成14.4 の同型と式の対応を指定し、
定理14.5 の正の式の保存・反映を選んだ側と入力に適用する。 -/
theorem law_side_iff (d : M ≅ N)
    (l : Law M.lang.P.signature) (l' : Law N.lang.P.signature)
    (hl : d.hom.lang.names.law l = l') (side : LawSide)
    (x : Assignment M.model.obj.carrier l.context) :
    (LawSide.formula l' side).Holds N.model.obj
      (Native.mapInputs d.hom x (congrArg Law.context hl)) ↔
    (LawSide.formula l side).Holds M.model.obj x := by
  subst l'
  cases side
  · exact Native.formula_iff d l.input x
  · exact Native.formula_iff d l.conclusion x

/-- 構成16.2a の名前付き Law の入力側・結論側の保存と反映。
構成14.4 の語彙の射の `written` が式と入力文脈の対応を与える。 -/
theorem named_law_side_iff (d : M ≅ N) (i : M.lang.P.laws.LawName) (side : LawSide)
    (x : Assignment M.model.obj.carrier (M.lang.P.laws.statement i).context) :
    (LawSide.formula (N.lang.P.laws.statement (d.hom.lang.laws i)) side).Holds N.model.obj
      (inputsEquiv d (congrArg Law.context (d.hom.lang.written i)) x) ↔
    (LawSide.formula (M.lang.P.laws.statement i) side).Holds M.model.obj x :=
  law_side_iff d _ _ (d.hom.lang.written i) side x

/-- 構成16.2a の入力の宣言支持。構成14.4 の語彙の同型は未使用の位置も含めて
入力文脈の sort 宣言を移す。 -/
theorem move_sorts {A B : Vocabulary I} (n : A ≅ B) (Γ : List A.P.signature.SortType) :
    Exact.declarations n '' Declaration.sorts (P := A.P) Γ =
      Declaration.sorts (P := B.P) (Γ.map n.hom.names.onSort) := by
  rw [Declaration.sorts_eq_image, Declaration.sorts_eq_image]
  ext d
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨_, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩

end SHIGURE.Diagnostic.Refinement
