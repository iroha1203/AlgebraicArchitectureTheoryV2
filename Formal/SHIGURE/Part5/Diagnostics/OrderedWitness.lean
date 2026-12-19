import Formal.SHIGURE.Part5.Diagnostics.OrderedRename
import Formal.SHIGURE.Part5.Transport.Observation

/-!
# 構成16.2a　完全な名前替えによる関係のwitnessの輸送

## Implementation notes

存在式の真偽だけでは、同じ入力で複数の値が本体を満たすときに記録した値を復元できない。
そこで第14章の `Witness` を固定した入力ごとに比較する。構成14.4 の担体同型を値に適用し、
値を先頭に加えた入力に定理14.5 の式の保存・反映を使うと、逆写像にも同じ式が使える。
-/

open CategoryTheory SHIGURE.Transport SHIGURE.Transport.Exact
universe u
noncomputable section
namespace SHIGURE.Diagnostic.Refinement

/-- 構成16.2a の `witnessEquiv` の往復に使う補題。第14章の `Witness` の本体と
入力を固定すると、値の一致から記録の一致が従う。 -/
private theorem witness_ext {S : Signature.{u}} {A : Structure S} {G : List S.SortType}
    {s : S.SortType} {q : Formula S (s :: G)} {y : Assignment A.carrier G}
    {a b : Witness A q y} (h : a.value = b.value) : a = b := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  change a = b at h
  subst b
  rfl

variable {I : Type u} {M N : Native I} {Γ : List M.lang.P.signature.SortType}
  {t : M.lang.P.signature.SortType} (d : M ≅ N)
  (p : Formula M.lang.P.signature (t :: Γ)) (x : Assignment M.model.obj.carrier Γ)

/-- 構成16.2a の Source に記録する関係のwitnessの全単射。構成14.4 の完全な名前替えの
実現成分 `d` から、指定した式の本体 `p` と入力 `x` を同時に移す。 -/
def witnessEquiv : Witness M.model.obj p x ≃
    Witness N.model.obj (t := d.hom.lang.names.onSort t)
      (d.hom.lang.names.formula p) (Native.mapInputs d.hom x rfl) := by
  let E := Structure.isoComponent (Native.structureIso d) t
  have h (v : M.model.obj.carrier t) :
      (d.hom.lang.names.formula p).Holds N.model.obj
        (Assignment.cons (E v) (Native.mapInputs d.hom x rfl)) ↔
      p.Holds M.model.obj (Assignment.cons v x) := by
    simpa only [Native.mapInputs, Assignment.map_cons, Assignment.mapSorts_cons] using
      Native.formula_iff d p (Assignment.cons v x)
  exact {
    toFun := fun w => ⟨E w.value, (h _).mpr w.valid⟩
    invFun := fun w => ⟨E.symm w.value, (h _).mp (by
      rw [Equiv.apply_symm_apply]
      exact w.valid)⟩
    left_inv := fun w => witness_ext (E.symm_apply_apply w.value)
    right_inv := fun w => witness_ext (E.apply_symm_apply w.value) }

/-- 構成16.2a の `witnessEquiv` の値の公式。指定されたwitnessの値を構成14.4 の
担体写像で送った像が、そのまま移動先での記録になる。 -/
theorem witnessEquiv_value (w : Witness M.model.obj p x) :
    (witnessEquiv d p x w).value = d.hom.state.onSort t w.value := rfl

/-- 構成16.2a の `witnessEquiv` の逆方向の値の公式。移動先の記録には
構成14.4 の同じ担体写像の逆を適用する。 -/
theorem witnessEquiv_symm_value (w : Witness N.model.obj (t := d.hom.lang.names.onSort t)
    (d.hom.lang.names.formula p) (Native.mapInputs d.hom x rfl)) :
    ((witnessEquiv d p x).symm w).value =
      (Structure.isoComponent (Native.structureIso d) t).symm w.value := rfl

end SHIGURE.Diagnostic.Refinement
