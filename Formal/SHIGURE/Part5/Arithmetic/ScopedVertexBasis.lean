import Formal.SHIGURE.Part5.Arithmetic.ScopedRows
import Formal.SHIGURE.Part5.Arithmetic.ScopedSmith

/-!
# 構成16.28　許可範囲を保つ整数再同定の基底

## Implementation notes

零次の群は固定頂点を落とすだけでは得られない。禁止辺への微分行列を整数基本変形し、右変換行列の末尾の列だけを残して許可複体の零次の基底に戻す。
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

variable [Finite V] [Finite (Edge V)] (r : V → ℕ)
    (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))

local notation "Δ₀" => Smith.integerForm (forbiddenMatrix L R S r b)

/-- 構成16.28 の零次整数基底。有限セル表示の頂点と辺の有限性、各頂点の指定整数基底を使う。 -/
def vertexBasis : Basis (Fin (Nat.card (Columns L r) - (Δ₀).diag.rank)) ℤ (L.C0 R S) :=
  (smithBasis (columnBasis L R r b) (rowBasis L R S r b) (forbidden L R S)).map
    (vertexKernel L R S).toIntLinearEquiv

/-- 構成16.28 の零次基底の各成分は、禁止辺行列の列基本変形から計算できる。 -/
theorem vertexBasis_repr (i : Fin (Nat.card (Columns L r)))
    (j : Fin (Nat.card (Columns L r) - (Δ₀).diag.rank)) :
    (columnBasis L R r b).repr
      ⟨(vertexBasis L R S r b j).val, (vertexBasis L R S r b j).property.1⟩ i =
       (Δ₀).change.right.val i (Smith.trailing (Δ₀).diag.cols j) := by
  rw [vertexBasis, Basis.map_apply]
  exact repr_smithBasis (columnBasis L R r b) (rowBasis L R S r b) (forbidden L R S) i j

end SHIGURE.Ariadne.Integral
