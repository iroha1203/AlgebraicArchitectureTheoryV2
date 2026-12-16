import Formal.SHIGURE.Part4.Ariadne.PartitionData
import Formal.SHIGURE.Part4.Ariadne.SpaceFinite

/-! # Dimensions of the two supports in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Partition
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k] (L : Layout K) (O : Set (Edge V))
  (U : Closed K) (R : Selection p q X) [∀ x, Module k (R.A x)]
variable [∀ x, FiniteDimensional k (R.A x)] (fin : K.IsFinite)
include fin

/-- The internal space is finite-dimensional even with no chosen ordering of the cells. -/
theorem private_finite : FiniteDimensional k (Private k L O U R) := by
  letI := Space.local1_finite k L.P U R fin
  infer_instance

/-- Public values are also finite-dimensional, independently of the permission set. -/
theorem public_finite : FiniteDimensional k (Public k L O U R) := by
  letI := Space.local1_finite k L.P U R fin
  infer_instance

end SHIGURE.Ariadne.Partition
