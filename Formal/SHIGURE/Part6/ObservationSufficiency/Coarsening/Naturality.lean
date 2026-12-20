import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Choice
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Invariant

/-!
# 定理20.9　自然な極大安全元と自己同型の固定元

## Implementation notes

原始表の全単射を射とする groupoid に、極大安全元の集合値関手を載せる。
関手の射は原始条件から証明した `Iso.maximal_transport` で制限できる。
固定元の検査では候補の部分型へ持ち上げずに済むよう、極大性と固定条件を分ける。
-/

namespace SHIGURE.Coarsening.Table

open CategoryTheory
universe u

/-- 定理20.9 の原始表の groupoid。すべての射が三つの原始条件を満たす同型である。 -/
instance : Groupoid.{u} Table.{u} where
  Hom := Table.Iso
  id := Table.Iso.refl
  comp := Table.Iso.trans
  id_comp := Table.Iso.refl_trans
  comp_id := Table.Iso.trans_refl
  assoc := Table.Iso.trans_assoc
  inv := Table.Iso.symm
  inv_comp := Table.Iso.symm_trans
  comp_inv := Table.Iso.trans_symm

/-- 定理20.9 の極大安全元の集合値関手。原始同型による輸送を使う。 -/
def maxima : Table.{u} ⥤ Type u where
  obj M := {R : M.Candidate // Maximal M.Safe R}
  map a R := ⟨Table.Iso.transport a R.val, Table.Iso.maximal_transport a R.val R.property⟩
  map_id M := by
    funext R
    exact Subtype.ext (Table.Iso.transport_refl R.val)
  map_comp a b := by
    funext R
    exact Subtype.ext (Table.Iso.transport_trans a b R.val)

/-- `maxima` の輸送は候補として見れば二つの分割の輸送。 -/
theorem maxima_map {M N : Table.{u}} (a : M.Iso N) (R : maxima.obj M) :
    (maxima.map a R).val = a.transport R.val := rfl

variable (M : Table.{u})

/-- 定理20.9 の自己同型による固定条件。 -/
def Fixed (R : M.Candidate) : Prop := ∀ a : M.Iso M, a.transport R = R

/-- 定理20.9 の自然な選択。M と同型な全対象を含む充満部分 groupoid 上で切断を取る。 -/
def Choosable : Prop := ((component M).ι ⋙ maxima).sections.Nonempty

/-- 定理20.9。自然な選択の存在と、全自己同型により固定される極大安全元の存在の同値。 -/
theorem choosable_iff :
    M.Choosable ↔ ∃ R : M.Candidate, Maximal M.Safe R ∧ M.Fixed R := by
  change ((component M).ι ⋙ maxima).sections.Nonempty ↔ _
  rw [sections_iff_fixed]
  constructor
  · rintro ⟨R, h⟩
    exact ⟨R.val, R.property, fun a => congrArg Subtype.val (h a)⟩
  · rintro ⟨R, hmax, h⟩
    exact ⟨⟨R, hmax⟩, fun a => Subtype.ext (h a)⟩

/-- 定理20.9 の生成式。固定元を同じ入力へ二通りの同型で運んでも値は等しい。 -/
theorem Fixed.transport_eq {M N : Table.{u}} {R : M.Candidate} (h : M.Fixed R)
    (a b : M.Iso N) : a.transport R = b.transport R := by
  calc
    a.transport R = b.transport ((a.trans b.symm).transport R) := by
      rw [Table.Iso.transport_trans, Table.Iso.transport_symm]
    _ = b.transport R := congrArg b.transport (h _)

end SHIGURE.Coarsening.Table
