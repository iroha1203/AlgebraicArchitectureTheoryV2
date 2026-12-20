import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Isomorphism
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Visible
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Cochain

/-!
# 構成20.8　可視基底の置換

## Implementation notes

可視範囲同士の対応を所属の同値で表す。逆像と順像について集合の等号で依存型を
書き換える方法では、セル一つで作用を評価するたびに型の移送が必要になる。
可視セルについては頂点名と順序対を直接輸送し、命題16.2 の合成で逆を検証する。
-/

namespace SHIGURE.Coarsening.Table.Iso

open Diagnostic
universe u

variable {M N : Table.{u}} (a : Iso M N)
  {A : Set M.T} {B : Set N.T} (h : ∀ t, t ∈ A ↔ a.t t ∈ B)

/-- 構成20.8 の同型で可視な頂点を移す。 -/
def vertex (x : (M.graph A).V) : (N.graph B).V :=
  ⟨a.v x.val, by
    obtain ⟨t, ht, ha⟩ := x.property
    exact ⟨a.t t, (a.support _ _).mp ht, (h _).mp ha⟩⟩

/-- 構成20.8 の同型で可視な辺を移す。 -/
def arrow (e : (M.graph A).E) : (N.graph B).E :=
  ⟨⟨(a.v e.val.val.1, a.v e.val.val.2), (a.edge _ _).mp e.val.property⟩, by
    obtain ⟨t, ht, ha⟩ := e.property
    exact ⟨a.t t, ⟨(a.support _ _).mp ht.1, (a.support _ _).mp ht.2⟩, (h _).mp ha⟩⟩

/-- 構成20.8 の基底の置換を命題16.2 のセル対応とする。 -/
def rename : CellMap (M.graph A) (N.graph B) where
  v := a.vertex h
  e x := some (a.arrow h x)
  f f := isEmptyElim f

/-- `rename` による頂点の像の頂点名。 -/
theorem rename_v (x : (M.graph A).V) :
    ((a.rename h).v x).val = a.v x.val := rfl

/-- `rename` による辺の像の順序対。 -/
theorem arrow_val (e : (M.graph A).E) :
    (a.arrow h e).val.val = (a.v e.val.val.1, a.v e.val.val.2) := rfl

/-- `rename` では全辺に像がある。 -/
theorem rename_e (e : (M.graph A).E) :
    (a.rename h).e e = some (a.arrow h e) := rfl

/-- 可視な同型が満たす命題16.2 の条件。 -/
theorem rename_compatible : (a.rename h).Compatible where
  edge e b he := by
    rw [rename_e] at he
    cases he
    exact ⟨rfl, rfl⟩
  collapse _ he := by cases he
  face f := isEmptyElim f
  cancel f := isEmptyElim f

include h in
/-- 可視範囲の対応を逆同型に移す。 -/
theorem symm_mem (y : N.T) : y ∈ B ↔ a.symm.t y ∈ A := by
  rw [h]
  change y ∈ B ↔ a.t (a.t.symm y) ∈ B
  rw [Equiv.apply_symm_apply]

/-- 構成20.8 の可視セルの置換の逆は逆同型から得られる。 -/
theorem rename_symm :
    (a.rename h).thenMap (a.symm.rename (a.symm_mem h)) = CellMap.identity (M.graph A) := by
  apply CellMap.ext
  · funext x
    exact Subtype.ext (a.v.symm_apply_apply x.val)
  · funext e
    exact congrArg some (Subtype.ext (Subtype.ext
      (Prod.ext (a.v.symm_apply_apply e.val.val.1) (a.v.symm_apply_apply e.val.val.2))))
  · funext f
    exact isEmptyElim f

/-- 構成20.8 の基底の置換は一次の余核上で全単射を誘導する。 -/
theorem rename_bijective :
    Function.Bijective (induced (a.rename h) (a.rename_compatible h)) :=
  induced_bijective _ (a.symm.rename (a.symm_mem h)) _ (a.symm.rename_compatible _)
    (a.rename_symm h) (a.symm.rename_symm (a.symm_mem h))

end SHIGURE.Coarsening.Table.Iso
