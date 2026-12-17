import Formal.SHIGURE.Part4.Ariadne.GlobalListRepairs
import Formal.SHIGURE.Part4.Ariadne.ListingBasis
import Formal.SHIGURE.Part4.Ariadne.SpaceFinite

/-! # Supplying the finite input spaces for global enumeration -/

noncomputable section
namespace SHIGURE.Ariadne.GlobalList
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
open Space

open Module
variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  [∀ x, FiniteDimensional k (R.A x)] [Fintype k]
  (L : Layout K) (fin : K.IsFinite)
include fin

/-- Step 5. With a finite presentation over a finite field, each
ambient space used by the global filters has a finite enumeration.
Finite bases in the proof are replaceable by the given input bases. -/
theorem finite_spaces :
    Finite L.Candidate ∧ Finite (G0 k L.P R) ∧ Finite (G1 k L.P R) ∧ Finite (G2 k L.P R) := by
  letI := fin.edges
  letI := global0_finite k L.P R fin
  letI := global1_finite k L.P R fin
  letI := global2_finite k L.P R fin
  letI := Listing.ofBasis (finBasis k (G0 k L.P R))
  letI := Listing.ofBasis (finBasis k (G1 k L.P R))
  letI := Listing.ofBasis (finBasis k (G2 k L.P R))
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end SHIGURE.Ariadne.GlobalList
