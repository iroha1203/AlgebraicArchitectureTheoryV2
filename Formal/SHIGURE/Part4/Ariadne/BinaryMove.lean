import Formal.SHIGURE.Part4.Ariadne.BinaryData
import Formal.SHIGURE.Part4.Ariadne.PatchCoordinates

/-! # Changing a local repair by a prescribed vertex cochain in Theorem 11.6

The chosen comparison is retained even when the differential of the
vertex cochain is zero. The same construction applies to each member
of a finite cover.
-/

noncomputable section
namespace SHIGURE.Ariadne.Binary
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- Realize the translated local solution as an actual repair. -/
def moved (A : LocalRepair H P U) (v : LocalKernel.C0 P U R) : LocalRepair H P U :=
  (A.solve.translate v).realize

/-- The effect of the move on all retained edges. -/
theorem moved_h (A : LocalRepair H P U) (v : LocalKernel.C0 P U R) :
    (moved A v).solve.h = A.solve.h + LocalKernel.d0 P U R v := by
  rw [moved, LocalSolution.solve_realize, LocalSolution.translate_h]

/-- Use the actual vertex cochain for the comparison to the moved repair. -/
def moveHom (A : LocalRepair H P U) (v : LocalKernel.C0 P U R) : A ⟶ moved A v :=
  LocalReident.ofTranslation ⟨v, moved_h A v⟩

/-- Reading the moving comparison recovers every vertex value. -/
theorem move_vertex (A : LocalRepair H P U) (v : LocalKernel.C0 P U R) :
    (moveHom A v).vertex = v := Subtype.ext rfl

/-- A move and a comparison with the same cochain have the same target. -/
theorem same_target {A B C : LocalRepair H P U} (f : A ⟶ B) (g : A ⟶ C)
    (h : f.vertex = g.vertex) : B = C := by
  apply (localRepairEquiv H P U).injective
  apply LocalSolution.ext
  change B.solve.h = C.solve.h
  exact f.translate.target.trans ((congrArg (fun v => A.solve.h + LocalKernel.d0 P U R v)
    h).trans g.translate.target.symm)

/-- Comparisons with different targets but the same vertex cochains have
the same components in the ambient category. -/
theorem app_of_vertex {A B C : LocalRepair H P U} (f : A ⟶ B) (g : A ⟶ C)
    (h : f.vertex = g.vertex) (x : U.vertices) : f.app x = g.app x :=
  congrArg (fun v : LocalKernel.C0 P U R => R.vertical (v.val x)) h

end SHIGURE.Ariadne.Binary
