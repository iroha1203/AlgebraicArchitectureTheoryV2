import Formal.SHIGURE.Part4.Ariadne.DemandMaps
import Formal.SHIGURE.Part4.Ariadne.ListingBasis
import Formal.SHIGURE.Part4.Ariadne.SpaceFinite
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite bases for the witness tests of Theorem 11.8

## Implementation notes

The obstruction space is a quotient of the relative face cochains.
Its dual has finite dimension over any field. Over a finite field,
`Listing.ofBasis` transports coefficient arrays to the functionals
and candidate values used by the support tests. Assuming enumerations
of these two spaces would leave their construction from the field
and the finite-dimensional kernels unexplained.
-/

noncomputable section
namespace SHIGURE.Ariadne.WitnessList
open CategoryTheory Quiver Demand
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
  [∀ x, FiniteDimensional k (R.A x)]
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)

/-- Theorem 11.8. The dual of the cokernel of the always allowed
block has finite dimension for a finite presentation. -/
theorem dual_finite (fin : K.IsFinite) :
    FiniteDimensional k (Module.Dual k (O k L R lin)) := by
  letI := Space.global2_finite k L.P R fin
  infer_instance

/-- Theorem 11.8. Over a finite field, enumerate every functional on
the common obstruction space before testing its value on the demand. -/
def dualList [Fintype k] (fin : K.IsFinite) : Fintype (Module.Dual k (O k L R lin)) :=
  letI := dual_finite k L R lin fin
  Listing.ofBasis (Module.finBasis k (Module.Dual k (O k L R lin)))

/-- Theorem 11.8. Enumerate all values of the finite-dimensional kernel
at the target of `d` over a finite field to test the candidate image. -/
def candidateList [Fintype k] (d : L.Candidate) : Fintype (R.A d.val.2.1) :=
  Listing.ofBasis (Module.finBasis k (R.A d.val.2.1))

end SHIGURE.Ariadne.WitnessList
