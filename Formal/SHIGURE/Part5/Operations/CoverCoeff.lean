import Formal.SHIGURE.Part5.Operations.Cover
import Formal.SHIGURE.Part4.DeformationsObstructions.CechLiftGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-!
# 構成16.12　交差の係数と頂点値

## Implementation notes

各非空交差には一つの値を取り、空交差では切断が一意となる。全てに同じ群を割り当てると、空交差での貼り合わせにも条件を要求してしまう。そこで非空性の証明からの関数空間を使う。
-/

open CategoryTheory Opposite
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
open Cech
variable (K : Cells.{z}) (M : Type u) [AddCommGroup M]

/-- 構成16.12 の係数を定理12.5 の交差図式に載せる。局所係数は任意の加法可換群。 -/
def starCoeff : Coeff (star K) where
  obj A := AddCommGrpCat.of (PLift A.unop.val.Nonempty → M)
  map f := AddCommGrpCat.ofHom {
    toFun := fun x h => x ⟨h.down.mono (leOfHom f.unop)⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 構成16.12 の係数制限は非空領域で値を保つ。 -/
theorem starCoeff_res {A B : Region (star K)} (h : A ≤ B)
    (x : sections (starCoeff K M) B) (a : A.val.Nonempty) :
    res (starCoeff K M) h x ⟨a⟩ = x ⟨a.mono h⟩ := rfl

/-- 構成16.12 の空交差の係数は自明。 -/
theorem starCoeff_empty (A : Region (star K)) (h : A.val = ∅) :
    Subsingleton (sections (starCoeff K M) A) :=
  ⟨fun _ _ => funext fun a => (a.down.ne_empty h).elim⟩

variable [LinearOrder K.V]

/-- 構成16.12 の頂点に対応する単体の交差は非空。 -/
theorem vertex_nonempty (s : Simplex K.V 0) : (overlap (star K) s).val.Nonempty := by
  rw [overlap_vertex]
  exact star_nonempty K _

/-- 構成16.12 と定理12.5 の零次コチェインを頂点で同定する。 -/
def vertexEquiv : Cochains (starCoeff K M) 0 ≃+ (K.V → M) where
  toFun x v := x (point v) ⟨vertex_nonempty K _⟩
  invFun y s _ := y (s 0)
  left_inv x := by
    funext s a
    obtain ⟨i,rfl⟩ := point.surjective s
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- 構成16.12 の零次同定は単体の唯一の頂点での評価。 -/
theorem vertexEquiv_apply (x : Cochains (starCoeff K M) 0) (s : Simplex K.V 0)
    (a : (overlap (star K) s).val.Nonempty) :
    vertexEquiv K M x (s 0) = x s ⟨a⟩ := by
  obtain ⟨i,rfl⟩ := point.surjective s
  rfl

/-- 構成16.12 の頂点族から定理12.5 の零次切断を得る式。 -/
theorem vertexEquiv_symm_apply (p : K.V → M) (s : Simplex K.V 0)
    (a : (overlap (star K) s).val.Nonempty) :
    (vertexEquiv K M).symm p s ⟨a⟩ = p (s 0) := rfl

end SHIGURE.Diagnostic.Operation
