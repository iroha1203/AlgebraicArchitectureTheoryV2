import Formal.SHIGURE.Part5.Arithmetic.ScopedForbidden
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Finite.Card

/-!
# 構成16.28　禁止辺行列の行と列

## Implementation notes

Smith 形への入力を Fin 添字の行列にするため、有限集合の列挙だけを選んで添字を振り直す。この操作で基底ベクトル自体は変わらない。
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

variable (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))

/-- 構成16.28 の非固定頂点と頂点核の基底添字。 -/
abbrev Columns := Σ x : ↥(L.P.verticesᶜ : Set V), Fin (r x.val)

/-- 構成16.28 の禁止辺と終点核の基底添字。 -/
abbrev Rows := Σ d : ↥(Sᶜ : Set L.Candidate), Fin (r d.val.val.2.1)

/-- 構成16.28 の禁止辺行列の列を定める整数基底。頂点の有限性は有限セル表示から得る。 -/
def columnBasis [Finite V] : Basis (Fin (Nat.card (Columns L r))) ℤ (L.P.rel0 R) := by
  classical
  letI := Fintype.ofFinite ↥(L.P.verticesᶜ : Set V)
  exact (remainingBasis R.A L.P.vertices r b).reindex (Finite.equivFin _)

/-- 構成16.28 の禁止辺行列の行を定める整数基底。候補の有限性は辺の有限性から従う。 -/
def rowBasis [Finite (Edge V)] : Basis (Fin (Nat.card (Rows L S r))) ℤ
    (∀ d : ↥(Sᶜ : Set L.Candidate), R.A d.val.val.2.1) := by
  classical
  letI := Fintype.ofFinite ↥(Sᶜ : Set L.Candidate)
  exact (Pi.basis fun d : ↥(Sᶜ : Set L.Candidate) => b d.val.val.2.1).reindex
    (Finite.equivFin _)

/-- 構成16.28 の固定頂点を除いた零次の座標から禁止辺への整数行列。 -/
def forbiddenMatrix [Finite V] [Finite (Edge V)] :=
  LinearMap.toMatrix (columnBasis L R r b) (rowBasis L R S r b) (forbidden L R S)

end SHIGURE.Ariadne.Integral
