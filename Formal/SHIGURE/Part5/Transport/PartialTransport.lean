import Formal.SHIGURE.Part3.QuotientsSymmetry.PartialQuotients
import Formal.SHIGURE.Part5.Transport.LinearFormula

/-!
# 第14章 §14.6　係数変更後の部分操作と定理9.20

## Implementation notes

部分操作ごとに像定義域を取り、その上の値を定めてから定理9.20の部分単項系を作る。
元の状態の商を先に取る方法では係数変更による交差の増分や値の降下失敗を
見落とすので、係数変更後の状態に対する同一視要求と観測を入力とする。
係数変更そのものが定義域を反映するとは仮定しない。
-/

open SHIGURE.QuotientsSymmetry
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.LinearDomain

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    {E O : Type u} (S : Type u) [CommRing S] [Algebra R S]
    (U : E → Submodule R M) (g : ∀ e, (U e).baseChange S →ₗ[S] S ⊗[R] M)
    (obs : S ⊗[R] M → O)

/-- §14.6 の像上で定義された値を持つ第9章の部分単項系。
定義される点だけで指定値を返し、観測は変更後の状態上で与える。 -/
def imageSystem : PartialUnarySystem E O where
  State := S ⊗[R] M
  operation e x := ⟨x ∈ (U e).baseChange S, fun h => g e ⟨x,h⟩⟩
  observe := obs

/-- §14.6 の像定義域と構成9.19の部分操作の定義域は一致する。 -/
theorem imageSystem_domain (e : E) (x : S ⊗[R] M) :
    ((imageSystem S U g obs).operation e x).Dom ↔ x ∈ (U e).baseChange S := Iff.rfl

/-- 命題14.15 で指定した降下値を部分操作として読む。 -/
theorem imageSystem_get (e : E) (x : (U e).baseChange S) :
    ((imageSystem S U g obs).operation e x.val).get x.property = g e x := rfl

/-- 命題14.15 と定理9.20。全ての指定値が降り、同一視要求を満たす商が存在する条件。
前半は各操作の連結像での消滅、後半は一意な降下値に対する観測合同の判定である。
後半だけなら値が降りない場合にも空虚に成立し得る。 -/
theorem exists_image_repair_iff (f : ∀ e, U e →ₗ[R] M)
    (rel : S ⊗[R] M → S ⊗[R] M → Prop) :
    (∃ v : ∀ e, (U e).baseChange S →ₗ[S] S ⊗[R] M,
      (∀ e x, v e (((U e).subtype.baseChange S).rangeRestrict x) = (f e).baseChange S x) ∧
      Nonempty (PartialQuotientRepair (imageSystem S U v obs) rel)) ↔
    (∀ e, ∀ x ∈ LinearMap.range (domainConnecting S (U e)), (f e).baseChange S x = 0) ∧
    ∀ v : ∀ e, (U e).baseChange S →ₗ[S] S ⊗[R] M,
      (∀ e x, v e (((U e).subtype.baseChange S).rangeRestrict x) = (f e).baseChange S x) →
      let A := imageSystem S U v obs
      generated A.totalize (A.liftRequirement rel) ≤ observationCongruence A.totalize := by
  constructor
  · rintro ⟨v,hv,hQ⟩
    have ht := fun e => (exists_value_iff S (U e) (f e)).mp ⟨v e, hv e⟩
    refine ⟨ht, fun w hw => ?_⟩
    have he : w = v := funext fun e =>
      ((existsUnique_value_iff S (U e) (f e)).mpr (ht e)).unique (hw e) (hv e)
    subst w
    exact (PartialUnarySystem.partialQuotientRepair_nonempty_iff (A := imageSystem S U v obs) rel).mp hQ
  · rintro ⟨ht,hQ⟩
    choose v hv using fun e => (exists_value_iff S (U e) (f e)).mpr (ht e)
    exact ⟨v,hv,(PartialUnarySystem.partialQuotientRepair_nonempty_iff (A := imageSystem S U v obs) rel).mpr (hQ v hv)⟩

section Flat
variable [Module.Flat R S] {N : ModuleCat.{u} R} (p : E → Formula N)
    (a : E → N →ₗ[R] N) (o : S ⊗[R] N → O)
    {rel : S ⊗[R] N → S ⊗[R] N → Prop}

local notation "Aₛ" => imageSystem S (fun e => Formula.solutions (p e))
    (fun e => flatValue S (Formula.solutions (p e))
      (LinearMap.domRestrict (a e) (Formula.solutions (p e)))) o

/-- 命題14.16 と定理9.20。平坦変更後の任意の修復について、商で操作できる点の
逆像は、変更した係数で式を解き直した定義域そのものである。 -/
theorem image_repair_domain (Q : PartialQuotientRepair Aₛ rel) (e : E) (x : S ⊗[R] N) :
    (Q.target.operation e (Q.q.toFun x)).Dom ↔ x ∈ (p e).extended S := by
  rw [← Q.q.domain_iff, imageSystem_domain, Formula.solutions_baseChange]

/-- 命題14.16 と定理9.20。変更後の式の解の上で、修復先での部分操作の値は
原始線形写像を係数変更してから射影した値に一致する。 -/
theorem image_repair_get (Q : PartialQuotientRepair Aₛ rel) (e : E) (x : (p e).extended S) :
    (Q.target.operation e (Q.q.toFun x.val)).get
        ((image_repair_domain S p a o Q e x.val).mpr x.property) =
      Q.q.toFun ((a e).baseChange S x.val) := by
  let y := (LinearEquiv.ofEq _ _ ((p e).solutions_baseChange S)).symm x
  exact (Q.q.operation_comm e y.val y.property).symm.trans
    (congrArg Q.q.toFun ((p e).value_on_extended S (a e) x))

end Flat
end SHIGURE.LinearDomain
