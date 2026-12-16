import Formal.SHIGURE.Part4.Ariadne.FiberRecover
import Formal.SHIGURE.Part4.Ariadne.FiberActual

/-! # Comparing every pair of actual local repairs in public coordinates -/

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
  (s : Blocks.Section (k := k) (X := Partition.Private k L O U R) (V := Space.C2 k L.P U R)
    (actual k lin L O U H e).D)

/-- All actual repairs, including their prescribed lifts, in the coordinates of (11.9). -/
def encode : LocalRepair H L.P U ≃ Point (actual k lin L O U H e) :=
  ((localRepairEquiv H L.P U).trans (unsplit k lin L O U H e).symm).trans
    (equivalence _ s).symm

/-- Recovering the pair reads the original two projections. -/
theorem pair_encode (A : LocalRepair H L.P U) :
    (recov _ s (encode k lin L O U H e s A)).val =
      Partition.split k L O U R (Space.correction k A) := by
  exact congrArg Subtype.val (recov_coord _ s ((unsplit k lin L O U H e).symm A.solve))

/-- The public coordinate is precisely the public projection of the original correction. -/
theorem encode_public (A : LocalRepair H L.P U) :
    (encode k lin L O U H e s A).1.val =
      (Partition.split k L O U R (Space.correction k A)).2 := rfl

/-- The original vertex displacement is the exact condition for an arrow of (11.10). -/
theorem encode_move (A C : LocalRepair H L.P U) (b : Space.C0 k L.P U R) :
    encode k lin L O U H e s C = move _ s (encode k lin L O U H e s A) b ↔
      Space.correction k C = Space.correction k A + Space.d0 k lin L.P U b := by
  rw [move_iff, pair_encode, pair_encode, actual_vertex, ← map_add]
  exact (Partition.split k L O U R).injective.eq_iff

end SHIGURE.Ariadne.Fiber
