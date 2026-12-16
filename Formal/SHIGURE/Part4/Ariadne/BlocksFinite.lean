import Formal.SHIGURE.Part4.Ariadne.BlocksActual
import Formal.SHIGURE.Part4.Ariadne.BlocksSection
import Formal.SHIGURE.Part4.Ariadne.PartitionFinite

/-! # Selecting a section at each finite region in Theorem 11.7 -/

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
variable [∀ x, FiniteDimensional k (R.A x)] (fin : K.IsFinite)

/-- Use a finite list of source vectors even when the field is infinite. -/
def finiteColumns {k : Type o} [Field k] {X : Type u} {V : Type w}
    [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
    (d : X →ₗ[k] V) [FiniteDimensional k X] : Section d :=
  fromBasis d (Module.finBasis k X)

/-- Choose a basis once, before any permission constraints. -/
def finiteSection : Section (k := k) (X := Partition.Private k L O U R) (V := Space.C2 k L.P U R)
    (actual k lin L O U H e).D := by
  letI := Partition.private_finite k L O U R fin
  exact finiteColumns (k := k) (X := Partition.Private k L O U R) (V := Space.C2 k L.P U R)
    (actual k lin L O U H e).D

/-- The chosen source columns invert the internal part on its entire image. -/
theorem finite_right (y : LinearMap.range (actual k lin L O U H e).D) :
    (actual k lin L O U H e).D ((finiteSection k lin L O U H e fin).lift y) = y.val :=
  (finiteSection k lin L O U H e fin).right y

end SHIGURE.Ariadne.Blocks
