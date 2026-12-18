import Formal.SHIGURE.Part5.Transport.TreeFactor
import Formal.SHIGURE.Part5.Transport.TreeEvaluation

/-!
# 構成14.6b　解釈に沿う生成元と関係元

## Implementation notes

解釈で同じ sort に送られる異なる sort の元を区別するため、添字を残した直和集合を
葉に使う。Law は出力を一つの sort として書いた等式に分解して、差をその自由加群の
元とする。翻訳項には第7章の代入による引き戻しをモデル条件を課す前に使う。
-/

open CategoryTheory SHIGURE.SemanticChanges.TensorTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Relative

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P Q : SemanticChanges.TensorTheory.Presentation k}
    (i : SemanticChanges.TensorTheory.Interpretation P Q) (A : Models P R)

/-- 解釈で指定の sort に送られる全ての担体の直和集合。 -/
abbrev leaves (t : Q.signature.SortType) :=
  Σ s : {s // i.onSort s = t}, A.obj.carrier s.val

/-- 生成元と目標操作で作った木の自由加群。 -/
abbrev raw := Tree.free R Q.signature (leaves i A)

/-- 元を一枚の葉からなる木に送る。商を取る前には線形ではない。 -/
def gen (s : P.signature.SortType) (x : A.obj.carrier s) :
    (raw i A).carrier (i.onSort s) :=
  Tree.generator R (σ := Q.signature) (G := leaves i A) ⟨⟨s,rfl⟩,x⟩

/-- Law を課す前にも使える翻訳操作の評価。 -/
abbrev reduct (R : Type u) [CommRing R] [Algebra k R] :=
  pullback (i.toSubstitution.mapScalars (algebraMap k R))

/-- 最小操作イデアルに入れる目標 Law、線形性、翻訳関係の元。 -/
inductive Relation : ∀ t, (raw i A).carrier t → Prop
  | law (l : Q.LawName) {t X} (p q : TensorExpression R Q.signature X (.sort t))
      (e : (Q.law l).mapScalars (algebraMap k R) = equation p q)
      (x : X.module (raw i A)) :
      Relation t (p.eval (raw i A) x - q.eval (raw i A) x)
  | zero (s) : Relation (i.onSort s) (gen i A s 0)
  | add (s) (x y : A.obj.carrier s) :
      Relation (i.onSort s) (gen i A s (x+y) - gen i A s x - gen i A s y)
  | smul (s) (r : R) (x : A.obj.carrier s) :
      Relation (i.onSort s) (gen i A s (r • x) - r • gen i A s x)
  | total (f : P.signature.Total)
      (x : ∀ j : TensorPosition (P.signature.totalArity f).inputs, A.obj.carrier j.1) :
      Relation (i.onSort (P.signature.totalArity f).output)
        (gen i A _ (A.obj.total f x) -
          (show (raw i A).carrier (i.onSort (P.signature.totalArity f).output) from
            ((reduct i R).obj (raw i A)).total f (fun j => gen i A j.1 (x j))))
  | quantity (q : P.signature.Quantity)
      (x : ∀ j : TensorPosition (P.signature.quantityArity q).inputs, A.obj.carrier j.1) :
      Relation (i.onSort (P.signature.quantityArity q).output)
        (gen i A _ (A.obj.quantity q x) -
          (show (raw i A).carrier (i.onSort (P.signature.quantityArity q).output) from
            ((reduct i R).obj (raw i A)).quantity q (fun j => gen i A j.1 (x j))))

/-- 構成14.6b の三種の関係元を含む最小の操作イデアルの閉性。 -/
theorem closed : Closed (raw i A) (generated (raw i A) (Relation i A)) :=
  closed_generated _ _

/-- 標準射が関係元を零に送る。 -/
theorem kills {t} {x : (raw i A).carrier t} (e : Relation i A t x) :
    (project (closed i A)).onSort t x = 0 :=
  (Submodule.Quotient.mk_eq_zero (generated (raw i A) (Relation i A) t)).mpr (contains _ _ _ e)

end SHIGURE.Transport.Multilinear.Relative
