import Formal.SHIGURE.Part3.SemanticChanges.TensorTheorySemantics
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# 構成14.6b　有限型付き木の自由加群

## Implementation notes

入力は sort ごとの変数の出現位置で添字付ける。有限個の子をもつ帰納型により
定数操作も葉の生成元とは別に残す。木の組で添字付けたテンソル積の基底上に
接ぎ合わせを定義するため、各 sort の木の集合に有限性を仮定する必要がない。
-/

open CategoryTheory Module
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {σ : Signature.{u}}

/-- 指定した葉と、目標理論の操作・可変出力の量からなる型付き木。 -/
inductive Tree (σ : Signature.{u}) (G : σ.SortType → Type u) : σ.SortType → Type u
  | leaf {s} (x : G s) : Tree σ G s
  | total (f : σ.Total) (t : ∀ i : TensorPosition (σ.totalArity f).inputs, Tree σ G i.1) :
      Tree σ G (σ.totalArity f).output
  | quantity (q : σ.Quantity) (t : ∀ i : TensorPosition (σ.quantityArity q).inputs, Tree σ G i.1) :
      Tree σ G (σ.quantityArity q).output

namespace Tree
variable (R : Type u) [CommRing R] {G : σ.SortType → Type u}

/-- 各 sort の自由加群。 -/
abbrev space (σ : Signature.{u}) (G : σ.SortType → Type u) (s : σ.SortType) :=
  ModuleCat.of R (Tree σ G s →₀ R)

/-- 一つの木に対応する基底ベクトル。 -/
def basis (σ : Signature.{u}) (G : σ.SortType → Type u) (s : σ.SortType) :
    Basis (Tree σ G s) R (space R σ G s) := Finsupp.basisSingleOne

/-- 任意の原始操作に対応する木の接ぎ合わせを多重線形に延長する。 -/
def graft {a : Arity σ.SortType}
    (op : (∀ i : TensorPosition a.inputs, Tree σ G i.1) → Tree σ G a.output) :
    TensorOperation R (space R σ G) a :=
  ((Basis.piTensorProduct (fun i : TensorPosition a.inputs => basis R σ G i.1)).constr R
    (fun t => basis R σ G a.output (op t))).compMultilinearMap (PiTensorProduct.tprod R)

/-- 全入力が木ならば、接ぎ合わせた一つの木のベクトルを得る。 -/
theorem graft_basis {a : Arity σ.SortType}
    (op : (∀ i : TensorPosition a.inputs, Tree σ G i.1) → Tree σ G a.output)
    (t : ∀ i : TensorPosition a.inputs, Tree σ G i.1) :
    graft R (a := a) op (fun i => basis R σ G i.1 (t i)) =
      basis R σ G a.output (op t) := by
  unfold graft
  rw [LinearMap.compMultilinearMap_apply,← Basis.piTensorProduct_apply,Basis.constr_basis]

/-- 各節の接ぎ合わせによる自由な多重線形構造。 -/
def free (σ : Signature.{u}) (G : σ.SortType → Type u) : TensorStructure R σ where
  carrier := space R σ G
  total f := graft R (a := σ.totalArity f) (.total f)
  quantity q := graft R (a := σ.quantityArity q) (.quantity q)

/-- 生成元自身を一枚の葉に入れる。 -/
def generator {s : σ.SortType} (x : G s) : (free R σ G).carrier s :=
  basis R σ G s (.leaf x)

end Tree
end SHIGURE.Transport.Multilinear
