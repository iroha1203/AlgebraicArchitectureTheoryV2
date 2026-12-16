import Formal.SHIGURE.Part4.Ariadne.BlocksSplit
import Formal.SHIGURE.Part4.Ariadne.SpaceEquation
import Formal.SHIGURE.Part4.Ariadne.PartitionEquivalence

/-! # Local blocks from the relative complex in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Blocks
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
  (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (e : L.P.Fixed H)

/-- Read both differentials and the signed defect from the original region. -/
def actual : System k (Partition.Private k L O U R) (Partition.Public k L O U R)
    (Space.C2 k L.P U R) (Space.C0 k L.P U R) :=
  ofSplit (Partition.split k L O U R) (Space.d1 k lin L.P U) (Space.d0 k lin L.P U)
    (Space.target k L.P U H e) (Space.d1_d0 k lin L.P U H)

/-- The two contributions add to the full face value. -/
theorem actual_equation (x : Partition.Private k L O U R) (z : Partition.Public k L O U R) :
    (actual k lin L O U H e).equation (x, z) =
      Space.d1 k lin L.P U ((Partition.split k L O U R).symm (x, z)) :=
  ofSplit_equation _ _ _ _ _ _ _

/-- Splitting an actual repair produces a solution of the block equation. -/
theorem actual_solution (A : LocalRepair H L.P U) :
    (actual k lin L O U H e).equation (Partition.split k L O U R (Space.correction k A)) =
      (actual k lin L O U H e).r := by
  have heq := actual_equation k lin L O U H e
    (Partition.split k L O U R (Space.correction k A)).1
    (Partition.split k L O U R (Space.correction k A)).2
  rw [Prod.mk.eta, LinearEquiv.symm_apply_apply] at heq
  exact heq.trans (A.solve.relative e)

/-- The action uses the same vertex labels and the same displacement. -/
theorem actual_vertex (b : Space.C0 k L.P U R) :
    ((actual k lin L O U H e).a b, (actual k lin L O U H e).c b) =
      Partition.split k L O U R (Space.d0 k lin L.P U b) := rfl

end SHIGURE.Ariadne.Blocks
