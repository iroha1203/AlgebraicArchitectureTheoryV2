import Formal.SHIGURE.Part5.Transport.MarkedGroup

/-!
# 定義15.7　中心化群から正規化への準同型

## Implementation notes

端点の圏の自己同型と中心化群を同一視すれば、構成15.6 の関手が誘導する準同型を左右の端点で使える。定理15.12 に渡す端点観測も同じ関手となる。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization
namespace Marked
variable {C : Type u} [Category.{v} C]

variable (X : Marked C)

/-- 定義15.7 の中心化群と構成15.6 の端点の圏の自己同型群の同型。 -/
def centralEquiv : central X ≃* Aut X where
  toFun a :=
    { hom := ⟨a.val.hom, ((mem_central X a.val).mp a.property).symm⟩
      inv := ⟨a.val.inv, (inv_square X.point.p a.val a.val a.property).symm⟩
      hom_inv_id := hom_ext a.val.hom_inv_id
      inv_hom_id := hom_ext a.val.inv_hom_id }
  invFun a := ⟨(underlying C).mapIso a, a.hom.comm.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- 定義15.7 の端点での中心化群の同型を元の射として読む。 -/
theorem centralEquiv_hom_f (a : central X) : (centralEquiv X a).hom.f = a.val.hom := rfl

/-- 定義15.7 の中心化群に戻る写像の計算。 -/
theorem centralEquiv_symm_hom (a : Aut X) :
    ((centralEquiv X).symm a).val.hom = a.hom.f := rfl

/-- 定義15.7 の各端点で自己同型を像へ送る準同型。 -/
def endpoint : central X →* Aut X.point :=
  ((observe C).mapAut X).comp (centralEquiv X).toMonoidHom

/-- 定義15.7 の端点の観測の式。 -/
theorem endpoint_hom_f (a : central X) :
    (endpoint X a).hom.f = X.point.p ≫ a.val.hom ≫ X.point.p := rfl

/-- 定義15.7 の端点で逆自己同型を圧縮した射が像での逆射になる。 -/
theorem endpoint_inv_f (a : central X) :
    (endpoint X a).inv.f = X.point.p ≫ a.val.inv ≫ X.point.p := rfl

variable (P : Comparison C)

/-- 定義15.7 の準同型 r。左右の端点で構成15.6 の関手を適用する。 -/
def project : G P →* Q P := (endpoint P.left).prodMap (endpoint P.right)

/-- 定義15.7 の準同型の両成分。 -/
theorem project_apply (g : G P) :
    project P g = (endpoint P.left g.1, endpoint P.right g.2) := rfl

end Marked

end SHIGURE.Transport.Normalization
