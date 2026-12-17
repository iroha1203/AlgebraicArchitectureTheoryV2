import Formal.SHIGURE.Part4.Ariadne.RelabelSupport

/-! # Actual repairs on the two presentations in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable (D : Marking C L M) (S : Set L.Candidate)

/-- Repackage the signed equation as a predicate on the ambient
edge family, retaining both support and the complete family. -/
def solutions (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    Solution H L S ≃ {h : R.C1 // h ∈ L.C1 R S ∧ R.d1 K h = -H.delta} where
  toFun A := ⟨A.h.val, A.h.property, A.equation⟩
  invFun h := ⟨⟨h.val, h.property.1⟩, h.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Theorem 11.9. Restrict the unrestricted correction bijection
using the two independently proved equivalences of conditions. -/
def signed : Solution H L S ≃ Solution H' M (scope D S) :=
  (solutions H L S).trans (((corrections C).subtypeEquiv
    (fun h => and_congr (support D S h) (equation C h))).trans
    (solutions H' M (scope D S)).symm)

/-- Theorem 11.9. Realize the transported solutions as operations
with their actual lifts, using Theorem 11.5 on both sides. -/
def objects : Repair H L S ≃ Repair H' M (scope D S) :=
  (repairEquiv H L S).trans ((signed D S).trans (repairEquiv H' M (scope D S)).symm)

/-- Read the corrected operations after changing the presentation. -/
theorem operations (A : Repair H L S) :
    (objects D S A).op = T.adjusted (corrections C A.coord) := rfl

/-- The bijection retains the entire correction, including zeros
at fixed and forbidden edges. -/
theorem coordinate (A : Repair H L S) :
    (objects D S A).coord = corrections C A.coord :=
  ((objects D S A).coord_unique _ (operations D S A).symm).symm

/-- The square on actual operations in Theorem 11.9. -/
theorem op (A : Repair H L S) (a : Edge V) :
    A.op a ≫ (C.j a.2.1).hom =
      (C.j a.1).hom ≫ (objects D S A).op (C.names.edges a) := by
  rw [operations, ← A.adjusted_coord]
  exact adjusted C A.coord a

end SHIGURE.Ariadne.Relabel
