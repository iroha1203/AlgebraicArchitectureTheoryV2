import Formal.SHIGURE.Part5.Arithmetic.PrimitiveFinite

/-!
# 定理16.29　整数次数での再同定・補正・面の比較

## Implementation notes

整数次数への零延長の自然性を使い、定理16.29 の有限検査に現れる写像を各次数で元の座標に戻す。比較を通じて同じ許可範囲で実際に作用する写像を特定する。
-/

open CategoryTheory Quiver
universe u v w t i j m n s r w' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  (φ : ∀ x, R.A x →+ R'.A x)
variable (h : ∀ e : Edge V, ∀ a : R.A e.1,
  φ e.2.1 (R.edgeRho e a) = R'.edgeRho e (φ e.1 a))
  (L : Layout K) (S : Set L.Candidate) (H : Frame K R) (H' : Frame K R')
open SHIGURE.Exhaustion

local notation "Fₛ" => inducedMap φ h L S H H'

/-- 定理16.29 の零次の整数比較が各頂点で再同定に作用する式。 -/
theorem induced_vertices (z : (complex L H S).X 0) :
    vertices L H' S (((Fₛ).f 0).hom z) = sendZero φ h L S (vertices L H S z) := by
  have e := nonnegative_natural (induced φ h L S H H').native (a := 0) (b := 0) rfl
  exact congrArg (fun v : ULift.{max u v s r t} (L.C0 R' S) => v.down)
    (ConcreteCategory.congr_hom e z)

/-- 定理16.29 の一次の整数比較が各辺の補正に作用する式。 -/
theorem induced_edges (z : (complex L H S).X 1) :
    edges L H' S (((Fₛ).f 1).hom z) = sendOne φ L S (edges L H S z) := by
  have e := nonnegative_natural (induced φ h L S H H').native (a := 1) (b := 1) rfl
  exact congrArg (fun v : ULift.{max u v s r t} (L.C1 R' S) => v.down)
    (ConcreteCategory.congr_hom e z)

/-- 定理16.29 の二次の整数比較が面の不一致に作用する式。 -/
theorem induced_faces (z : (complex L H S).X 2) :
    faces L H' S (((Fₛ).f 2).hom z) = sendTwo φ L (faces L H S z) := by
  have e := nonnegative_natural (induced φ h L S H H').native (a := 2) (b := 2) rfl
  exact congrArg (fun v : ULift.{max u v s r t} (L.C2 R') => v.down)
    (ConcreteCategory.congr_hom e z)

end SHIGURE.Ariadne.Integral
