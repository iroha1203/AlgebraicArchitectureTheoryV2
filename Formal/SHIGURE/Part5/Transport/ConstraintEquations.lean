import Formal.SHIGURE.Part5.Transport.ConstraintLabel
import Formal.SHIGURE.Part5.Transport.ConstraintRaw

/-!
# 構成14.10c　生記録間の全行列比較に対する方程式

## Implementation notes

定義8.5 の両記録の係数、比較行列と逆行列の成分を同時に変数にする。
原始写像・辺・固定同定・保持値の各可換式は、各成分で有限和積をとり、
多項式なら各単項式の係数を比較する。方程式の選択によらない形で保存を示す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]

open MvPolynomial
variable (D : Input k)

/-- 両方向の比較行列の成分を指定する添字。 -/
abbrev MatrixSlot (i : D.Index) :=
  Σ v : D.shape.Vertex, Σ s : (theoryAtShape (D.spec i) D.shape (D.same i) v).obj.signature.SortType,
    Bool × Fin (rankAtShape (D.spec i) D.shape (D.same i) v s) ×
      Fin (rankAtShape (D.spec i) D.shape (D.same i) v s)

/-- 一方の記録の全変数。 -/
abbrev RawSlot (i : D.Index) := (D.spec i).Coordinate ⊕ (D.spec i).UnitName

/-- 二つの記録とその比較行列を同時に読むための変数。 -/
abbrev Slot (i j : D.Index) := RawSlot D i ⊕ RawSlot D j ⊕ MatrixSlot D i

/-- 比較の各翻訳同型に指定した可換式を差の多項式で表す。 -/
abbrev Equations := ∀ {i j : D.Index}, (i ⟶ j) → Set (MvPolynomial (Slot D i j) k)

/-- 逆元の候補を含む全生記録の値。 -/
def rawValues (x : Raw D R) : RawSlot D x.index → R := Sum.elim x.data.coordinates x.inverse

/-- 正方向と逆方向を同じ変数集合で扱う。 -/
def matrixValues {i : D.Index} (g : Basis D R i) : MatrixSlot D i → R
  | ⟨v,s,false,a,c⟩ => (g v s).val a c
  | ⟨v,s,true,a,c⟩ => (g v s).inv a c

/-- 比較の全成分に対する同時代入。 -/
def assign (x y : Raw D R) (f : Label D R x.index y.index) : Slot D x.index y.index → R :=
  Sum.elim (rawValues D x) (Sum.elim (rawValues D y) (matrixValues D f.basis))

variable [Algebra k R] [Algebra k S]

/-- 構造保存に使う座標代入の全成分を移す。 -/
theorem assign_map (b : R →ₐ[k] S) (x y : Raw D R) (f : Label D R x.index y.index) :
    assign D (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) =
      fun z => b (assign D x y f z) := by
  funext z
  rcases z with (c | t) | ((c | t) | ⟨v,s,_ | _,a,d⟩)
  · exact congrFun (x.data.mapCoefficients_coordinates b) c
  · rfl
  · exact congrFun (y.data.mapCoefficients_coordinates b) c
  all_goals rfl

/-- 許容性の検査を仮定しない、指定された比較方程式の解。 -/
def matchesAll (E : Equations D) (x y : Raw D R) (f : Label D R x.index y.index) : Prop :=
  ∀ p ∈ E f.arrow, aeval (assign D x y f) p = 0

/-- 構成14.10c の比較保存式。任意の生記録の間の全ての解を送る。 -/
theorem matchesAll_map (E : Equations D) (b : R →ₐ[k] S) {x y : Raw D R}
    {f : Label D R x.index y.index} (h : matchesAll D E x y f) :
    matchesAll D E (rawMap D b x) (rawMap D b y) (f.map b.toRingHom) := by
  intro p hp
  rw [assign_map]
  exact (comp_aeval_apply (assign D x y f) b p).symm.trans
    ((congrArg b (h p hp)).trans (map_zero b))

end SHIGURE.Transport.Constraint
