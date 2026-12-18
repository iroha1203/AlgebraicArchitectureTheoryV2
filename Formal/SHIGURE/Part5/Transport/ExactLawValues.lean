import Formal.SHIGURE.Part5.Transport.ExactReadout

/-!
# 定理14.5　宣言支持と Law の入力・結論の照合

## Implementation notes

Law を満たすという全称条件だけでは、個々の入力での読みを比較できない。
第1章の正の式の評価を両側で使い、名前を変えた構造への射を同一署名の射に
直してから反映を示す。評価する入力を逆向きに選び直す必要はない。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Exact

variable {I : Type u} {a b : Vocabulary I}

/-- 完全な対応で、全種類の原始宣言と Law 名が同時に可逆となる。 -/
def declarations (e : a ≅ b) : Declaration a.P ≃ Declaration b.P where
  toFun := declaration e.hom
  invFun := declaration e.inv
  left_inv d := by
    rw [← declaration_comp, e.hom_inv_id]
    exact Vocabulary.rename_id d
  right_inv d := by
    rw [← declaration_comp, e.inv_hom_id]
    exact Vocabulary.rename_id d

/-- 逆方向も支持を保つため、制限に用いる宣言の依存を反映する。 -/
theorem depends_iff (e : a ≅ b) (d t : Declaration a.P) :
    declarations e t ∈ Declaration.dependsOn b.P (declarations e d) ↔
      t ∈ Declaration.dependsOn a.P d := by
  refine ⟨fun h => ?_, e.hom.support d t⟩
  have ht : (declarations e).symm (declarations e t) ∈ Declaration.dependsOn a.P
      ((declarations e).symm (declarations e d)) := e.inv.support _ _ h
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ht

/-- 閉じた宣言文脈を逆像で引き戻す。 -/
def context (f : a ⟶ b) (U : DeclarationContext b.P) : DeclarationContext a.P where
  declarations := declaration f ⁻¹' U.declarations
  closed := by
    intro d hd t ht
    exact U.closed hd (f.support d t ht)

namespace Native

variable {X Y : Native I}

/-- 任意の射で Law の各正の式の成立を対応する位置へ送る。 -/
theorem formula_map (f : X ⟶ Y) {Γ : List X.lang.P.signature.SortType}
    (p : Formula X.lang.P.signature Γ) (x : Assignment X.model.obj.carrier Γ)
    (h : p.Holds X.model.obj x) :
    (f.lang.names.formula p).Holds Y.model.obj (mapInputs f x rfl) :=
  (f.lang.names.restrict_formula_iff Y.model.obj p _).mp (f.state.holds_map p x h)

/-- 同型の担体写像を、同じ署名上での構造同型として読む。 -/
def structureIso (e : X ≅ Y) :
    X.model.obj ≅ e.hom.lang.names.restrict Y.model.obj where
  hom := e.hom.state
  inv := cast (congrArg₂ StructureMap (Eq.refl _)
    (restrict_roundtrip ((vocabulary I).mapIso e) X.model.obj))
    (e.hom.lang.names.restrictStructureMap e.inv.state)
  hom_inv_id := by
    apply StructureMap.ext
    intro s x
    have h := congrArg (fun f : X ⟶ X => Sigma.mk (β := X.model.obj.carrier)
      (f.lang.names.onSort s) (f.state.onSort s x)) e.hom_inv_id
    have he := (Sigma.mk.inj h).2
    rw [comp_apply, id_apply] at he
    change (cast _ _ : StructureMap _ _).onSort s (e.hom.state.onSort s x) = x
    rw [StructureMap.cast_onSort (Eq.refl _) (restrict_roundtrip ((vocabulary I).mapIso e) X.model.obj)]
    simp only [cast_eq, SignatureNames.restrictStructureMap_apply]
    exact eq_of_heq ((cast_heq _ _).trans he)
  inv_hom_id := by
    apply StructureMap.ext
    intro s x
    have h := congrArg (fun f : Y ⟶ Y => Sigma.mk (β := Y.model.obj.carrier)
      (f.lang.names.onSort (e.hom.lang.names.onSort s))
      (f.state.onSort (e.hom.lang.names.onSort s) x)) e.inv_hom_id
    have he := (Sigma.mk.inj h).2
    rw [comp_apply, id_apply] at he
    change e.hom.state.onSort s ((cast _ _ : StructureMap _ _).onSort s x) = x
    rw [StructureMap.cast_onSort (Eq.refl _) (restrict_roundtrip ((vocabulary I).mapIso e) X.model.obj)]
    simp only [cast_eq, SignatureNames.restrictStructureMap_apply]
    have hs := congrArg (fun f : X ⟶ X => f.lang.names.onSort s) e.hom_inv_id
    exact eq_of_heq ((Values.apply_congr e.hom hs.symm (cast_heq _ _)).trans he)

/-- 輸送による Law の入力と結論を含む全ての正の式の保存と反映。 -/
theorem formula_iff (e : X ≅ Y) {Γ : List X.lang.P.signature.SortType}
    (p : Formula X.lang.P.signature Γ) (x : Assignment X.model.obj.carrier Γ) :
    (e.hom.lang.names.formula p).Holds Y.model.obj (mapInputs e.hom x rfl) ↔
      p.Holds X.model.obj x := by
  refine ⟨fun h => ?_, formula_map e.hom p x⟩
  let i := structureIso e
  have hm := (e.hom.lang.names.restrict_formula_iff Y.model.obj p
    (x.map e.hom.state.onSort)).mpr h
  have hr := i.inv.holds_map p (x.map i.hom.onSort) hm
  rwa [Structure.assignment_hom_inv i] at hr

end Native
end SHIGURE.Transport.Exact
