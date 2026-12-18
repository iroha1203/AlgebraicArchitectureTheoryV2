import Formal.SHIGURE.Part5.Transport.TensorStage
import Formal.SHIGURE.Part5.Transport.TensorUniversal

/-!
# 定理14.2　指定部分操作を含む元の図式からの実現

## Implementation notes

命題4.10 の検査は元の図式の全域部分について行う。一方、指定グラフを
再評価するのはその係数で条件が通るときに限る。第4章の全係数での実現が
与えられている場合は、この比較が同じ部分操作の上の比較であることを確認する。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.TensorClause
open TensorRealization TensorDomainStructure SemanticChanges.TensorTheory

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P Q : Signature.{u}} {i : SemanticChanges.TensorTheory.Substitution k P Q}
  (d : Translation i) (A : Diagrams k Q)
  (u : ∀ p, Function.Injective (project ((d.graph p).eval A)))

/-- 命題4.10 の普遍入力で検査した Law は、グラフの再評価後の全ての入力で成立する。 -/
theorem Translation.native_law {Γ : List P.SortType} {s : P.SortType}
    (t t' : TensorTerm P Γ s) (c : Stage d A R)
    (test : let D := (d.reduct A u).toTensorStructure
      ∀ (n : TensorPosition Γ → ℕ) (m : ∀ j : TensorPosition Γ, Fin (n j) → D.carrier j.1),
        t.eval (extendStructure k (MvPolynomial ((j : TensorPosition Γ) × Fin (n j)) k) D)
            (formalInput D n m) -
          t'.eval (extendStructure k (MvPolynomial ((j : TensorPosition Γ) × Fin (n j)) k) D)
            (formalInput D n m) = 0) :
    let E := ((d.change (algebraMap k R)).reduct c.model (c.unique u)).toTensorStructure
    ∀ x : (j : TensorPosition Γ) → E.carrier j.1, t.eval E x = t'.eval E x :=
  (native_tensor_law i A.toTensorStructure t t').mp test R

/-- 第4章の実現があるとき、全ての係数での実現と今回の図式のグラフを同定する。 -/
theorem Translation.native_graph (c : Stage d A R) (h : A.AdmitsBaseChange)
    (g : (d.reduct A u).AdmitsBaseChange) (p : P.Partial) :
    let B := TensorDomainStructure.extend R (d.reduct A u) g
    valueGraph (B.dom p) (B.partialValue p) =
      ((d.change (algebraMap k R)).graph p).eval (TensorDomainStructure.extend R A h) :=
  d.changed_graph R A c.source u c.target c.graph p

end SHIGURE.Transport.TensorClause
