import Formal.SHIGURE.Part4.Ariadne.TowerContractAction
import Formal.SHIGURE.Part4.Ariadne.TowerContractFaces
import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead

/-! # Composition with a tower map in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

open Subdivision
variable {T : Triple p q p' q' X Y} {e : Edge V}
  (F : Subdivision.Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)
  (a : Preserves T H H')

/-- Contract the two segments, then apply the comparison at each vertex. -/
def Preserves.after :
    Comparison ((layout e L).scopedComplex (F.frame H) (scope e L h S))
      (L.scopedComplex H' S) where
  app n := ((a.comparison L S).app n).comp ((F.contraction L h S H).f n).hom
  square n x := by
    refine ((a.comparison L S).square n _).trans ?_
    apply congrArg ((a.comparison L S).app (n + 1))
    exact ConcreteCategory.congr_hom ((F.contraction L h S H).comm n (n+1)) x

/-- Actual operations of the composite comparison. -/
def Preserves.afterRepairs :
    Repair (F.frame H) (layout e L) (scope e L h S) ⥤ Repair H' L S :=
  F.shrink L h S H ⋙ a.repairs L S

variable {A B₁ : Repair (F.frame H) (layout e L) (scope e L h S)}

/-- The image of the actual two-segment composite is the new operation. -/
theorem Preserves.after_op (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    send T (x := e.1) (y := e.2.1) (A.op (first e) ≫ A.op (second e)) =
      ((a.afterRepairs F L h S).obj A).op e := by
  rw [F.contraction_action L h S H A]
  exact a.op L S _ e

/-- The degree-one action of the composite on actual repairs. -/
theorem Preserves.after_one (A : Repair (F.frame H) (layout e L) (scope e L h S)) :
    ((a.after F L h S).app 1 (ULift.up A.solve.h)).down =
      ((a.afterRepairs F L h S).obj A).solve.h := by
  change scoped1 L S T R R' (((F.contraction L h S H).f 1 (ULift.up A.solve.h)).down) = _
  rw [F.contraction_repair L h S H A]
  exact (a.solve_edge L S _).symm

/-- Every vertex reidentification of the composite uses its degree-zero map. -/
theorem Preserves.after_zero (g : A ⟶ B₁) :
    ((a.after F L h S).app 0 (ULift.up g.translate.b)).down =
      ((a.afterRepairs F L h S).map g).translate.b := rfl

end SHIGURE.Ariadne.TowerMap
