import Formal.SHIGURE.Part4.Ariadne.SubdivisionNativeDecomposition
import Formal.SHIGURE.Part4.Ariadne.ScopeArrow

/-! # The contraction cochain map in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Factor
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Take the first projection in the splitting of Theorem 11.12. -/
def contraction : (layout e L).scopedComplex (F.frame H) (scope e L h S) ⟶
    L.scopedComplex H S := (F.coordinates L h S H).fst

/-- This projection is the forward map of the deformation retraction. -/
theorem contraction_eq :
    F.contraction L h S H = (F.deformation L h S H).hom := rfl

/-- The projection commutes with enlarging the permission set. -/
theorem contraction_natural {T : Set L.Candidate} (a : S ⊆ T) :
    (layout e L).scopeMap (F.frame H) (scope_mono e L h a) ≫ F.contraction L h T H =
      F.contraction L h S H ≫ L.scopeMap H a := by
  apply HomologicalComplex.hom_ext
  intro n
  match n with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

/-- On degree zero the comparison forgets the new vertex. -/
theorem contraction_zero (b : (layout e L).C0 F.selection (scope e L h S)) :
    ((F.contraction L h S H).f 0 (ULift.up b)).down.val = F.restrictVertex b.val := rfl

/-- On degree one the projection contracts each path representing an old edge. -/
theorem contraction_one (a : (layout e L).C1 F.selection (scope e L h S)) :
    ((F.contraction L h S H).f 1 (ULift.up a)).down.val = F.collapse a.val := rfl

/-- The label on the old edge uses the transport on the second segment. -/
theorem contraction_pair (a : (layout e L).C1 F.selection (scope e L h S)) :
    ((F.contraction L h S H).f 1 (ULift.up a)).down.val e =
      (show R.A e.2.1 from a.val (second e)) + F.rhoRight (a.val (first e)) :=
  F.collapse_pair a.val

end SHIGURE.Ariadne.Subdivision.Factor
