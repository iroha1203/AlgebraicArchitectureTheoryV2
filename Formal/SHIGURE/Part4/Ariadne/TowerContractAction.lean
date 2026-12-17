import Formal.SHIGURE.Part4.Ariadne.TowerContractData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivNatural
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairLabels
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordOperation

/-! # The actual operations and vertex comparisons of contraction -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Factor
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

variable (A B' : Repair (F.frame H) (layout e L) (scope e L h S))

/-- The edge coordinate of the old repair is precisely the degree-one projection. -/
theorem contraction_repair :
    ((F.contraction L h S H).f 1 (ULift.up A.solve.h)).down =
      ((F.shrink L h S H).obj A).solve.h :=
  Subtype.ext (F.pairForward_coord L h S H A).1.symm

/-- The projected label represents the composite of the two repaired operations. -/
theorem contraction_action :
    A.op (first e) ≫ A.op (second e) = ((F.shrink L h S H).obj A).op e := by
  have hc : ((F.shrink L h S H).obj A).coord = F.collapse A.coord :=
    (F.pairForward_coord L h S H A).1
  rw [← A.adjusted_coord, ← ((F.shrink L h S H).obj A).adjusted_coord, hc]
  exact F.adjusted_pair A.coord

/-- On arrows the degree-zero map gives all the labels of the contracted arrow. -/
theorem contraction_reident (f : A ⟶ B') :
    ((F.contraction L h S H).f 0 (ULift.up f.translate.b)).down =
      ((F.shrink L h S H).map f).translate.b := rfl

/-- The actual automorphism at every old vertex is retained. -/
theorem contraction_app (f : A ⟶ B') (x : V) :
    ((F.shrink L h S H).map f).app x = f.app (Node.old x) := rfl

end SHIGURE.Ariadne.Subdivision.Factor
