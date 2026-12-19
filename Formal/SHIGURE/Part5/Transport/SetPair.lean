import Formal.SHIGURE.Part5.Transport.SetCongruence

/-!
# 構成14.6b　合同関係と二つの sort の例

## Implementation notes

二つの真理値集合を結ぶ恒等写像を単項操作として使う。入力の二元を同一視したら、
その出力も同一視しなければならないことを生成された合同関係で確認する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

namespace Pair

/-- 一つの単項操作で二つの sort を結ぶ署名。 -/
def signature : Signature where
  SortType := Bool
  Total := Unit
  totalArity _ := ⟨[true],false⟩
  Rel := Empty
  relInputs := Empty.elim
  Partial := Empty
  partialArity := Empty.elim
  Quantity := Empty
  quantityArity := Empty.elim

/-- 操作を真理値の恒等写像で解釈する。 -/
def bits : Structure signature where
  carrier _ := Bool
  total _ x := x .here
  quantity q := nomatch q
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p

/-- 入力の sort だけを一点にする同値関係族。 -/
def inputs (s : signature.SortType) : Setoid (bits.carrier s) := cond s ⊤ ⊥

/-- 単項操作の引数。 -/
def arg (b : Bool) : Assignment bits.carrier [true] := ⟨fun _ => b⟩

/-- 入力だけを同一視する候補は合同ではない。 -/
theorem fails : ¬ Compatible bits inputs := by
  intro h
  have e := h.total () (arg true) (arg false) (by
    intro s v
    cases v with
    | here => trivial
    | there v => exact nomatch v)
  change true = false at e
  cases e

/-- 入力の二元を生成対として課す。 -/
def seed : Pairs bits := fun s x y => s = true ∧ x = true ∧ y = false

/-- 生成対は入力側の指定された向きに限る。 -/
theorem seed_test : seed true true false ∧ ¬ seed false true false :=
  ⟨⟨rfl,rfl,rfl⟩,fun h => nomatch h.1⟩

/-- 生成した同値関係は合同。 -/
theorem succeeds : Compatible bits (generated bits seed) := compatible bits seed

/-- 入力側での同一視は出力側にも伝わる。 -/
theorem forces : (generated bits seed false).r true false := by
  apply succeeds.total () (arg true) (arg false)
  intro s v
  cases v with
  | here => exact contains bits seed true true false ⟨rfl,rfl,rfl⟩
  | there v => exact nomatch v

end Pair
end SHIGURE.Transport.Equational
