import Formal.SHIGURE.Part1.Models
import Mathlib.Data.ZMod.Basic

/-!
# 例15.13　端点とタグを持つ有限モデル

## Implementation notes

頂点とタグに二元体を使う。sort は false が V、true が A。操作は false が始点、true が終点である。追加の Law は置かない。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Tag

/-- 例15.13 の二つの sort と二つの単項操作。 -/
def symbols : Signature.{0} where
  SortType := Bool
  Total := Bool
  totalArity _ := ⟨[true], false⟩
  Quantity := Empty
  Rel := Empty
  Partial := Empty
  quantityArity := Empty.elim
  relInputs := Empty.elim
  partialArity := Empty.elim

/-- 例15.13 の空の Law 族。 -/
def theory : Theory.{0} := ⟨symbols, Empty, Empty.elim⟩

/-- 例15.13 の矢の集合。 -/
abbrev Edge := ZMod 2 × ZMod 2 × ZMod 2

/-- 例15.13 の頂点と矢の解釈。 -/
def carrier : Bool → Type
  | false => ZMod 2
  | true => Edge

/-- 例15.13 の端点を取り出す操作を実装した構造。 -/
def data : Structure symbols where
  carrier := carrier
  total b xs := if (show Bool from b) then (show Edge from xs.head).2.1 else
    (show Edge from xs.head).1
  relation e := nomatch e
  partialDomain e := nomatch e
  partialValue e := nomatch e
  quantity e := nomatch e

/-- 例15.13 の意味圏の対象。 -/
def model : Model theory := ⟨data, fun e => nomatch e⟩

/-- 例15.13 では両 sort の状態観測の値域は一点。 -/
def observation (s : Bool) (_ : model.obj.carrier s) : Unit := ()

/-- 例15.13 の意味射は全て両 sort で状態観測を保つ。 -/
theorem preserves (f : model ⟶ model) (s : Bool) (x : model.obj.carrier s) :
    observation s (f.hom.onSort s x) = observation s x := rfl

/-- 例15.13 の端点ごとの写像とタグの変換を意味射として構成する。 -/
def act (v : ZMod 2 → ZMod 2) (t : Edge → ZMod 2) : model ⟶ model :=
  ⟨{ onSort := fun s => match (show Bool from s) with
       | false => v
       | true => fun x : Edge => (v x.1, v x.2.1, t x)
     total_comm := by intro b xs; cases (show Bool from b) <;> rfl
     quantity_comm e := nomatch e
     partial_mem e := nomatch e
     partial_comm e := nomatch e
     relation_mem e := nomatch e }⟩

end SHIGURE.Transport.Tag
