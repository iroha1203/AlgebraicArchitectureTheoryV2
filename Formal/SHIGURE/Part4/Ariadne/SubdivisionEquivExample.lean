import Formal.SHIGURE.Part4.Ariadne.SubdivisionEquivComponent
import Formal.SHIGURE.Part4.Ariadne.SubdivisionShapePermissionExample
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorIdentity
import Formal.SHIGURE.Part4.Ariadne.ReferenceDefectExample

/-! # Why the other composite in Theorem 11.12 needs a natural isomorphism -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- For a repair with nonzero first correction, contracting and
then taking the zero section changes the very object, even though
all its old vertex identifications can remain fixed. -/
theorem changed_object (A : Repair (F.frame H) (layout e L) (scope e L h S)) (ha : A.coord (first e) ≠ 0) :
    (F.insertZero L h S H).obj ((F.shrink L h S H).obj A) ≠ A ∧
      (F.restoreAt L h S H A).vertex Node.mid ≠ 0 := by
  refine ⟨fun j => ha ?_, (F.restoreAt_mid L h S H A).symm ▸ ha⟩
  exact (congrArg (fun b => b.coord (first e)) j.symm).trans
    (F.insertZero_coord L h S H _).1

end Factor

open ReferenceExample CellExample

/-- Fix the first loop and subdivide the second. Starting with the
identity repair and any nonidentity group element constructs an
actual change of object with nonzero middle reidentification. -/
theorem loop_change (G : Type w) [CommGroup G] [Nontrivial G] :
    let H := ReferenceExample.frame (1 : G)
    let F := unitFactor H (loop true)
    let h := (eligible true).mpr rfl
    ∃ A : Repair (F.frame H) (layout (loop true) sample) (scope (loop true) sample h ∅),
      (F.insertZero sample h ∅ H).obj ((F.shrink sample h ∅ H).obj A) ≠ A ∧
        (F.restoreAt sample h ∅ H A).vertex Node.mid ≠ 0 := by
  intro H F h
  have hz : H.delta = 0 := funext fun f => (delta_iff (1 : G) f).mpr rfl
  let s : Solution H sample ∅ := ⟨0, by
    change (ReferenceExample.selection G).d1 cells 0 = -H.delta
    rw [map_zero, hz, neg_zero]⟩
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  let a : F.Mid := coordinate vertex g
  refine ⟨(F.pairBackward sample h ∅ H).obj (s.realize, ⟨a⟩),
    F.changed_object sample h ∅ H _ ?_⟩
  rw [(F.pairBackward_segments sample h ∅ H s.realize a).1]
  intro he
  exact hg (congrArg ((ReferenceExample.selection G).act (x := vertex)) he)

end SHIGURE.Ariadne.Subdivision
