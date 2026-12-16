import Formal.SHIGURE.Part4.Ariadne.BlocksActual
import Formal.SHIGURE.Part4.Ariadne.FiberData

/-! # Original solutions and the two blocks before elimination in (11.9) -/

noncomputable section
namespace SHIGURE.Ariadne.Fiber
open Blocks
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)
  (L : Layout K) (O : Set (Edge V)) (U : Closed K) (H : Frame K R) (e : L.P.Fixed H)

/-- Reassemble the internal and public values to solve the original equation. -/
def unsplit : Solution (actual k lin L O U H e) ≃ LocalSolution H L.P U :=
  Equiv.trans {
    toFun p := ⟨(Partition.split k L O U R).symm p.val,
      (actual_equation k lin L O U H e p.val.1 p.val.2).symm.trans p.property⟩
    invFun h := ⟨Partition.split k L O U R h.val, by
      have he := actual_equation k lin L O U H e
        (Partition.split k L O U R h.val).1 (Partition.split k L O U R h.val).2
      rw [Prod.mk.eta, LinearEquiv.symm_apply_apply] at he
      exact he.trans h.property⟩
    left_inv p := Subtype.ext ((Partition.split k L O U R).apply_symm_apply p.val)
    right_inv h := Subtype.ext ((Partition.split k L O U R).symm_apply_apply h.val) }
    (Space.solutions k lin L.P U H e).symm

/-- The recombination does not change any edge value. -/
theorem unsplit_apply (p : Solution (actual k lin L O U H e)) :
    (unsplit k lin L O U H e p).h = (Partition.split k L O U R).symm p.val := rfl

/-- Decomposing the correction retains the two actual support projections. -/
theorem unsplit_symm (a : LocalSolution H L.P U) :
    ((unsplit k lin L O U H e).symm a).val = Partition.split k L O U R a.h := rfl

end SHIGURE.Ariadne.Fiber
