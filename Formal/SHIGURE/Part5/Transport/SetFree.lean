import Formal.SHIGURE.Part1.ModelSemantics
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# 構成14.6b　集合値の自由構造

## Implementation notes

第1章の署名、構造、項、Law を用いる。任意集合の元を生成元とするため、
有限文脈に変数を持つ項と区別して、各 sort の生成元を直接葉に持つ木を使う。
操作の子は第1章の型付き変数で添字付ける。量も一つの全域操作とみなす。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

/-- 構成14.6b の等式理論の Law 条件。関係と部分操作の空性は別途与える。 -/
def Equations (T : Theory.{u}) : Prop :=
  ∀ l, ∃ (Γ : List T.signature.SortType) (s : T.signature.SortType)
    (p q : Term T.signature Γ s), T.law l = Law.equality p q

/-- 生成元を葉に持つ有限項。入力が空の節は定数を表す。 -/
inductive Word (σ : Signature.{u}) (G : σ.SortType → Type u) : σ.SortType → Type u
  | leaf {s} (x : G s) : Word σ G s
  | total (f : σ.Total)
      (x : ∀ {s}, Var (σ.totalArity f).inputs s → Word σ G s) :
      Word σ G (σ.totalArity f).output
  | quantity (q : σ.Quantity)
      (x : ∀ {s}, Var (σ.quantityArity q).inputs s → Word σ G s) :
      Word σ G (σ.quantityArity q).output

variable {σ : Signature.{u}} [IsEmpty σ.Rel] [IsEmpty σ.Partial]

/-- 構成14.6b の項を担体とし、操作記号の付加で演算する構造。 -/
def free (G : σ.SortType → Type u) : Structure σ where
  carrier := Word σ G
  total f x := .total f x.get
  quantity q x := .quantity q x.get
  relation r := isEmptyElim r
  partialDomain p := isEmptyElim p
  partialValue p := isEmptyElim p

/-- 自由構造への生成元の挿入。 -/
def generator {G : σ.SortType → Type u} {s} (x : G s) : (free (σ := σ) G).carrier s :=
  .leaf x

end SHIGURE.Transport.Equational
