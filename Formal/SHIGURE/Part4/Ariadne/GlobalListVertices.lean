import Formal.SHIGURE.Part4.Ariadne.GlobalListArrows
import Formal.SHIGURE.Part4.Ariadne.ListingBasis

/-! # Direct enumeration of global arrows from vertex and edge bases -/

noncomputable section
namespace SHIGURE.Ariadne.GlobalList
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Space
variable [DecidableEq k] [Fintype k] {S : Set L.Candidate}
  {n m : ℕ} (b : Module.Basis (Fin n) k (G0 k L.P R))
  (c : Module.Basis (Fin m) k (G1 k L.P R))
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)

/-- Theorem 11.7, step 5. Given finite bases, enumerate all actual
arrows between the two endpoints using the direct differential.
No basis for the stabilizer needs to be supplied. -/
def homFromBases (A B : Repair H L S) : Fintype (A ⟶ B) := by
  letI := Listing.ofBasis b
  exact Fintype.ofEquiv _ (arrowEquiv (List.ofFn c.coord) lin A B
    (Eliminate.separates (k := k) (Y := G1 k L.P R) c))

end SHIGURE.Ariadne.GlobalList
