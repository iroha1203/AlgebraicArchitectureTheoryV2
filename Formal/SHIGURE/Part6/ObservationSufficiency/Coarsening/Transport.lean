import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Isomorphism
import Mathlib.Order.Hom.Basic

/-!
# 構成20.8　分割の輸送と商表の同型

## Implementation notes

同値関係を逆全単射で引き戻すと、合成則は関係の点ごとの式から従う。
商の対応には `Quotient.congr` を使い、代表の選択や商型の等号による書き換えを避ける。
商辺の持ち上げと支持の合併を両方向に移すので、商表の同型を追加で指定する必要がない。
-/

namespace SHIGURE.Coarsening

universe u

namespace Partition

variable {X Y : Type u} (P : Partition X) (a : X ≃ Y)

/-- 構成20.8 の一つの分割の輸送。 -/
def transport : Partition Y :=
  ⟨P.rel.comap a.symm, fun x y => P.test (a.symm x) (a.symm y)⟩

/-- `transport` の所属を逆全単射で計算する。 -/
theorem transport_rel (x y : Y) :
    (P.transport a).rel x y ↔ P.rel (a.symm x) (a.symm y) := Iff.rfl

/-- 構成20.8 の同型は二元が同一視される条件を保存し反映する。 -/
theorem rel_transport (x y : X) :
    P.rel x y ↔ (P.transport a).rel (a x) (a y) := by
  rw [transport_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- 構成20.8 の商の全単射。 -/
def classes : P.Class ≃ (P.transport a).Class :=
  Quotient.congr a (P.rel_transport a)

/-- 商写像と `classes` の可換性。 -/
theorem classes_proj (x : X) :
    P.classes a (P.proj x) = (P.transport a).proj (a x) := rfl

/-- 構成20.8 の輸送が一つの分割の包含を保つ。 -/
theorem transport_mono {P Q : Partition X} (h : P ≤ Q) :
    P.transport a ≤ Q.transport a := fun _ _ hxy => h hxy

end Partition

namespace Table.Iso

variable {M N K : Table.{u}} (a : Iso M N)

/-- 構成20.8 の候補の輸送。値、頂点の二つの表をそれぞれ移す。 -/
def transport (R : M.Candidate) : N.Candidate :=
  (R.1.transport a.t, R.2.transport a.v)

/-- 定理20.9 の恒等同型の作用。 -/
theorem transport_refl (R : M.Candidate) : (refl M).transport R = R := rfl

/-- 定理20.9 の合成の作用。 -/
theorem transport_trans (b : Iso N K) (R : M.Candidate) :
    (a.trans b).transport R = b.transport (a.transport R) := rfl

/-- 始域の候補は逆同型による再輸送で復元される。 -/
theorem symm_transport (R : M.Candidate) :
    a.symm.transport (a.transport R) = R := by
  rw [← transport_trans, trans_symm, transport_refl]

/-- 終域の候補は逆同型で引き戻してから輸送すると復元される。 -/
theorem transport_symm (R : N.Candidate) :
    a.transport (a.symm.transport R) = R := by
  rw [← transport_trans, symm_trans, transport_refl]

/-- `transport` は二つの分割の包含を保つ。 -/
theorem transport_mono : Monotone a.transport :=
  fun _ _ h => ⟨Partition.transport_mono _ h.1, Partition.transport_mono _ h.2⟩

/-- 構成20.8 の輸送は包含順序の同型を誘導する。 -/
def orderIso : M.Candidate ≃o N.Candidate where
  toFun := a.transport
  invFun := a.symm.transport
  left_inv := a.symm_transport
  right_inv := a.transport_symm
  map_rel_iff' := by
    intro R Q
    change a.transport R ≤ a.transport Q ↔ R ≤ Q
    refine ⟨fun h => ?_, fun h => a.transport_mono h⟩
    have k := a.symm.transport_mono h
    rwa [a.symm_transport, a.symm_transport] at k

variable (R : M.Candidate)

/-- 構成20.8 の商支持の合併は輸送と可換。 -/
theorem quotient_support (x : R.2.Class) (y : R.1.Class) :
    (M.quotient R).support x y ↔ (N.quotient (a.transport R)).support
      (R.2.classes a.v x) (R.1.classes a.t y) := by
  constructor
  · rintro ⟨v, t, h, rfl, rfl⟩
    exact ⟨a.v v, a.t t, (a.support _ _).mp h, rfl, rfl⟩
  · rintro ⟨w, u, h, hw, hu⟩
    obtain ⟨v, rfl⟩ := a.v.surjective w
    obtain ⟨t, rfl⟩ := a.t.surjective u
    exact ⟨v, t, (a.support _ _).mpr h, (R.2.classes a.v).injective hw,
      (R.1.classes a.t).injective hu⟩

/-- 構成20.8 の向き、縮約、平行な像の合併は輸送と可換。 -/
theorem quotient_edge (x y : R.2.Class) :
    (M.quotient R).edge x y ↔ (N.quotient (a.transport R)).edge
      (R.2.classes a.v x) (R.2.classes a.v y) := by
  constructor
  · rintro ⟨hne, v, w, h, rfl, rfl⟩
    exact ⟨fun e => hne ((R.2.classes a.v).injective e), a.v v, a.v w,
      (a.edge _ _).mp h, rfl, rfl⟩
  · rintro ⟨hne, v', w', h, hv, hw⟩
    obtain ⟨v, rfl⟩ := a.v.surjective v'
    obtain ⟨w, rfl⟩ := a.v.surjective w'
    exact ⟨fun e => hne (congrArg (R.2.classes a.v) e), v, w,
      (a.edge _ _).mpr h, (R.2.classes a.v).injective hv, (R.2.classes a.v).injective hw⟩

/-- 構成20.8 の原始表の同型から生成される商表の同型。 -/
def quotient : Iso (M.quotient R) (N.quotient (a.transport R)) where
  s := a.s
  t := R.1.classes a.t
  v := R.2.classes a.v
  read x := congrArg (a.transport R).1.proj (a.read x)
  edge := a.quotient_edge R
  support := a.quotient_support R

/-- `quotient` は商 reading の値の写像と可換。 -/
theorem quotient_t (x : M.T) :
    (a.quotient R).t (R.1.proj x) = (a.transport R).1.proj (a.t x) := rfl

/-- `quotient` は商頂点の写像と可換。 -/
theorem quotient_v (x : M.V) :
    (a.quotient R).v (R.2.proj x) = (a.transport R).2.proj (a.v x) := rfl

end Table.Iso
end SHIGURE.Coarsening
