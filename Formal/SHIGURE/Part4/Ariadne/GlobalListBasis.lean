import Formal.SHIGURE.Part4.Ariadne.GlobalListFinite

/-! # The primitive enumeration with the finite inputs of Theorem 11.7 -/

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

open Module
variable [DecidableEq k] [Fintype k] [Fintype L.Candidate]
  {n m : ℕ} {dim : V → ℕ}
  (b : Basis (Fin n) k (G1 k L.P R)) (c : Basis (Fin m) k (G2 k L.P R))
  (basis : ∀ x, Basis (Fin (dim x)) k (R.A x))
  (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1), R.edgeRho d (r • a) = r • R.edgeRho d a)
  (e : L.P.Fixed H)

/-- Theorem 11.7, step 5. Use all edge arrays and the rows of the
face and vertex bases. Every scope uses the same bases and differential.
The field enumeration and basis data suffice, with no input listing
of repairs. -/
def fromBases (S : Set L.Candidate) [DecidablePred (· ∈ S)] : Fintype (Repair H L S) := by
  letI := Listing.ofBasis b
  exact enumerate S (fun x => List.ofFn (basis x).coord) (List.ofFn c.coord) lin e
    (SharedTest.basis_rows basis) (Eliminate.separates (k := k) (Y := G2 k L.P R) c)

end SHIGURE.Ariadne.GlobalList
