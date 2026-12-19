import Formal.SHIGURE.Part5.Transport.SetTerms
import Formal.SHIGURE.Part5.Transport.SetFactor

/-!
# 構成14.6b　集合値の生成元と生成対

## Implementation notes

生成元には解釈前の sort を添える。目標の項等式と源の演算の翻訳だけを課す。
商上で Law を検証するとき、自由構造上で全ての項の値が計算できることを使う。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Equational

variable {S T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (i : Interpretation S T) (A : Model S)

/-- 目標の各 sort への原像で添字付けた直和集合。 -/
abbrev leaves (t : T.signature.SortType) :=
  Σ s : {s // i.onSort s = t}, A.obj.carrier s.val

/-- 目標の記号と源の担体から作る項の自由構造。 -/
abbrev raw := free (σ := T.signature) (leaves i A)

/-- 生成元を一つの葉として表す。 -/
def gen (s) (x : A.obj.carrier s) : (raw i A).carrier (i.onSort s) :=
  generator (σ := T.signature) (G := leaves i A) ⟨⟨s,rfl⟩,x⟩

/-- 合同関係の生成対。目標の等式は任意の代入、翻訳は全操作と量を対象にする。 -/
inductive Relation : ∀ s, (raw i A).carrier s → (raw i A).carrier s → Prop
  | law (l : T.LawName) {Γ s} (p q : Term T.signature Γ s)
      (e : T.law l = Law.equality p q) (x : Assignment (raw i A).carrier Γ) :
      Relation s (p.totalValue (raw i A) x) (q.totalValue (raw i A) x)
  | total (f : S.signature.Total) (x : Assignment A.obj.carrier (S.signature.totalArity f).inputs) :
      Relation (i.onSort (S.signature.totalArity f).output)
        (gen i A _ (A.obj.total f x)) (translated i (raw i A) (.total f) (x.map (gen i A)))
  | quantity (q : S.signature.Quantity)
      (x : Assignment A.obj.carrier (S.signature.quantityArity q).inputs) :
      Relation (i.onSort (S.signature.quantityArity q).output)
        (gen i A _ (A.obj.quantity q x)) (translated i (raw i A) (.quantity q) (x.map (gen i A)))

/-- 目標の Law と翻訳を課した最小合同関係。 -/
theorem closed : Compatible (raw i A) (generated (raw i A) (Relation i A)) :=
  compatible _ _

/-- 生成対の両成分は商で一致する。 -/
theorem identifies {s x y} (e : Relation i A s x y) :
    (project (closed i A)).onSort s x = (project (closed i A)).onSort s y :=
  Quotient.sound (contains _ _ _ _ _ e)

/-- 任意の代入を持ち上げると商で目標の全ての Law が従う。 -/
theorem satisfies (eqs : Equations T) : T.Holds (quotient (closed i A)) := by
  intro l
  obtain ⟨Γ,s,p,q,e⟩ := eqs l
  rw [e, Law.holds_equality_totalValue_iff]
  intro x
  obtain ⟨y,rfl⟩ := assignment_surjective (closed i A) Γ x
  rw [← totalValue_map,← totalValue_map]
  exact identifies i A (.law l p q e y)

/-- 構成14.6b の集合値等式理論で得る商モデル。 -/
def model (eqs : Equations T) : Model T :=
  ⟨quotient (closed i A),satisfies i A eqs⟩

/-- 生成元の同値類。 -/
def image (s) (x : A.obj.carrier s) : (quotient (closed i A)).carrier (i.onSort s) :=
  (project (closed i A)).onSort _ (gen i A s x)

end SHIGURE.Transport.Equational
