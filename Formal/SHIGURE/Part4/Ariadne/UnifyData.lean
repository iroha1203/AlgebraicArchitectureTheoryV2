import Formal.SHIGURE.Part4.Ariadne.AssemblyCompare
import Formal.SHIGURE.Part4.Ariadne.AssemblyGroupoid
import Formal.SHIGURE.Part4.Ariadne.PatchCoordinates
import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Projecting an actual repair into a local representation in (11.8)

## Implementation notes

Use the full-permission projection of Theorem 11.6 after forgetting
only the proof that forbidden edges are fixed. The original proof
then gives the public zero test for any prescribed scope.
-/

noncomputable section
namespace SHIGURE.Ariadne.Unify
open Assembly Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
variable {S T : Set L.Candidate}
variable (C : Chart k L H)

/-- Projection into the original local groupoid at any scope. -/
def restrict (S : Set L.Candidate) : Repair H L S ⥤ LocalRepair H L.P C.U :=
  repairInclusion L H (Set.subset_univ S) ⋙ Patch.project H L C.U

/-- Projection to a single member followed by coordinate extraction. -/
def project (S : Set L.Candidate) : Repair H L S ⥤ C.Obj :=
  restrict C S ⋙ C.put

/-- Each original vertex label is retained, even when it acts trivially. -/
theorem vertex {A D : Repair H L S} (f : A ⟶ D) (x : C.U.vertices) :
    (label ((project C S).map f)).val x = f.vertex x.val := rfl

/-- Local recovery gives the original operation on every retained edge. -/
theorem operation (A : Repair H L S) (d : C.U.edges) :
    (C.get.obj ((project C S).obj A)).op d.val = A.op d.val := by
  rw [show (project C S).obj A = C.put.obj ((restrict C S).obj A) from rfl, C.get_put]
  exact LocalRepair.ofGlobal_op ((repairInclusion L H (Set.subset_univ S)).obj A) C.U d

/-- Restriction of the correction agrees with the original global cochain. -/
theorem correction (A : Repair H L S) (d : C.U.edges) :
    (C.get.obj ((project C S).obj A)).solve.h.val d = A.coord d.val := by
  change (C.get.obj (C.put.obj (LocalRepair.ofGlobal
    ((repairInclusion L H (Set.subset_univ S)).obj A) C.U))).solve.h.val d = _
  rw [C.get_put, Patch.edge_project]
  rfl

/-- The public value at the original candidate name. -/
theorem candidate (A : Repair H L S) (d : L.Candidate) (hd : d.val ∈ C.U.edges) :
    C.value ((project C S).obj A) ⟨d.val, hd⟩ = A.coord d.val :=
  (C.get_candidate _ _ d.property).trans (correction C A ⟨d.val, hd⟩)

/-- The projected point passes the original scope test. -/
theorem allowed (A : Repair H L S) : C.Allowed S ((project C S).obj A) :=
  fun d hd h => (candidate C A d hd).trans (A.admissible.2 d h)

end SHIGURE.Ariadne.Unify
