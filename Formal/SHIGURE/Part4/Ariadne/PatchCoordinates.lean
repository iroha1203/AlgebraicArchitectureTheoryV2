import Formal.SHIGURE.Part4.Ariadne.PatchData
import Formal.SHIGURE.Part4.Ariadne.RepairArrows

/-! # The same relative vertex restriction on comparison arrows in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.Patch
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}

/-- The relative vertex cochain is restricted by the same map as in degree zero. -/
theorem vertex_restrict {A B : LocalRepair H P W} (i : U.Sub W) (f : A ⟶ B) :
    (restrictHom i f).vertex = LocalKernel.res0 P R i f.vertex := rfl

/-- The global comparison projects by the degree-zero relative restriction. -/
theorem vertex_project {A B : Repair H L Set.univ} (U : Closed K) (f : A ⟶ B) :
    (projectHom U f).vertex = LocalKernel.cut0 L.P U R ⟨f.vertex, f.relative⟩ := rfl

/-- Read the restriction of each edge correction from the local operation. -/
theorem edge_restrict (i : U.Sub W) (A : LocalRepair H P W) :
    (A.restrict i).solve.h = LocalKernel.res1 P R i A.solve.h := by
  rw [LocalRepair.solve_restrict]
  rfl

/-- The degree-one component also agrees with the global projection. -/
theorem edge_project (U : Closed K) (A : Repair H L Set.univ) :
    (LocalRepair.ofGlobal A U).solve.h = LocalKernel.cut1 L.P U R ⟨A.coord, A.admissible.1⟩ := by
  rw [LocalRepair.solve_ofGlobal]
  rfl

end SHIGURE.Ariadne.Patch
