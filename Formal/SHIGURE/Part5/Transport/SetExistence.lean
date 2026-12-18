import Formal.SHIGURE.Part5.Transport.SetFree
import Formal.SHIGURE.Part1.NameOnlyInterpretations

/-!
# 構成14.6b　非空性を課す一つの存在式

## Implementation notes

一つの sort を持ち記号を持たない署名に、第1章の正の存在式を唯一の Law として課す。
同じ署名の空担体で全ての項等式が成立することから、この Law が等式理論の
場合には属さないことを検査する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

namespace Existence

/-- 一つの sort だけで記号のない署名。 -/
def signature : Signature.{u} where
  SortType := PUnit
  Total := PEmpty
  totalArity f := nomatch f
  Rel := PEmpty
  relInputs r := nomatch r
  Partial := PEmpty
  partialArity p := nomatch p
  Quantity := PEmpty
  quantityArity q := nomatch q

/-- 任意の集合を許す元の理論。 -/
abbrev sets : Theory.{u} := signature.emptyTheory

/-- 非空性を表す存在式だけを課す拡張。 -/
def inhabited : LawExtension sets.{u} where
  LawName := PUnit
  law _ := ⟨[], .truth, .ex (s := PUnit.unit) .truth⟩
  includes l := nomatch l

/-- 任意の集合を唯一の sort の担体にする。 -/
def ofType (X : Type u) : Model sets.{u} where
  obj := {
    carrier := fun _ => X
    total f := nomatch f
    quantity q := nomatch q
    relation r := nomatch r
    partialDomain p := nomatch p
    partialValue p := nomatch p }
  property l := nomatch l

/-- 第1章の存在式の解釈は担体が非空であることと同値。 -/
theorem holds_iff (A : Structure sets.{u}.signature) :
    inhabited.theory.Holds A ↔ Nonempty (A.carrier PUnit.unit) := by
  constructor
  · intro h
    obtain ⟨x,_⟩ := h PUnit.unit Assignment.empty True.intro
    exact ⟨x⟩
  · rintro ⟨x⟩ l e _
    exact ⟨x,True.intro⟩

/-- 空集合には存在式が成立しない。 -/
theorem empty_fails : ¬ inhabited.{u}.theory.Holds (ofType PEmpty).obj :=
  fun h => (holds_iff _ |>.mp h).elim fun x => nomatch x

/-- 2点集合は存在式を満たす。 -/
def two : Model inhabited.{u}.theory :=
  ⟨(ofType (ULift Bool)).obj, (holds_iff _).mpr ⟨ULift.up true⟩⟩

/-- 同じ署名で変数の等式だけを課す理論。 -/
def diagonal : Theory.{u} where
  signature := signature
  LawName := PUnit
  law _ := Law.equality (Γ := [PUnit.unit]) (.var .here) (.var .here)

/-- 変数の等式は等式理論の条件を満たす。 -/
theorem accepted : Equations diagonal.{u} :=
  fun _ => ⟨[PUnit.unit],PUnit.unit,.var .here,.var .here,rfl⟩

/-- 存在式は等式理論の条件を満たさない。空集合上の項の値は必ず一致する。 -/
theorem rejected : ¬ Equations inhabited.{u}.theory := by
  intro h
  letI : IsEmpty inhabited.{u}.theory.signature.Partial := inferInstanceAs (IsEmpty PEmpty)
  apply empty_fails.{u}
  intro l
  obtain ⟨Γ,s,p,q,e⟩ := h l
  rw [e,Law.holds_equality_totalValue_iff]
  intro x
  exact nomatch p.totalValue (ofType PEmpty).obj x

end Existence
end SHIGURE.Transport.Equational
