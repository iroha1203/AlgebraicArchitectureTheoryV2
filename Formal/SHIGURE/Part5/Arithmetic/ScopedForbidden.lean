import Formal.SHIGURE.Part5.Arithmetic.ScopedRemove
import Mathlib.Algebra.Module.Submodule.Ker

/-!
# 構成16.28　禁止辺への制限の整数核

## Implementation notes

固定頂点で零になる群を始域に取る。固定辺での零条件は既に相対微分が保証するので、行列の行には未許可の候補だけを置く。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (L : Layout K) (R : Selection p q X) (S : Set L.Candidate)

/-- 構成16.28 の再同定から、禁止された候補辺における補正座標を読む。 -/
def forbidden : L.P.rel0 R →ₗ[ℤ] (∀ d : ↥(Sᶜ : Set L.Candidate), R.A d.val.val.2.1) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun b d => (L.P.rd0 R b).val d.val.val
    map_zero' := by funext d; rw [map_zero]; rfl
    map_add' := by intro b c; funext d; rw [map_add]; rfl }

/-- 構成16.28 の禁止辺行列を定義する微分の成分。 -/
theorem forbidden_apply (b : L.P.rel0 R) (d : ↥(Sᶜ : Set L.Candidate)) :
    forbidden L R S b d = R.d0 b.val d.val.val := rfl

/-- 構成16.28 の零次の項は相対零次群から禁止辺への微分の核。 -/
def vertexKernel : LinearMap.ker (forbidden L R S) ≃+ L.C0 R S where
  toFun b := ⟨b.val.val, (L.mem_C0 R S _).mpr
    ⟨b.val.property, (L.P.rd0 R b.val).property, fun d hd =>
      congrFun (LinearMap.mem_ker.mp b.property) ⟨d,hd⟩⟩⟩
  invFun b := ⟨⟨b.val,b.property.1⟩, LinearMap.mem_ker.mpr
    (funext fun d => b.property.2.2 d.val d.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- 構成16.28 の整数核から許可範囲への同型は各頂点で値を変えない。 -/
theorem vertexKernel_apply (b : LinearMap.ker (forbidden L R S)) :
    (vertexKernel L R S b).val = b.val.val := rfl

end SHIGURE.Ariadne.Integral
