import Formal.SHIGURE.Part4.Ariadne.WitnessListInput
import Formal.SHIGURE.Part4.Ariadne.GlobalListBasis
import Formal.SHIGURE.Part4.Ariadne.GlobalListVertices

/-! # Direct repair lists at the scopes found by the dual tests

## Implementation notes

Use the finite bases of the actual relative spaces to supply the
original filters of Theorem 11.7. In particular, arrow enumeration
starts from all vertex labels, preserving nontrivial stabilizers.
-/

noncomputable section
namespace SHIGURE.Ariadne.WitnessList
open CategoryTheory Quiver
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
open Space
open Demand
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable {H : Frame K R} (e : L.P.Fixed H)
variable [∀ x, FiniteDimensional k (R.A x)] [Fintype k] [DecidableEq k] (fin : K.IsFinite)
open Module

/-- Theorem 11.8. For any scope, list the repairs by the primitive
equations using the finite bases of Theorem 11.7. -/
def objects (fin : K.IsFinite) (S : Finset L.Candidate) : Fintype (Repair H L S) := by
  classical
  letI := indices L fin
  letI := global1_finite k L.P R fin
  letI := global2_finite k L.P R fin
  exact GlobalList.fromBases (dim := fun x => finrank k (R.A x))
    (finBasis k (G1 k L.P R)) (finBasis k (G2 k L.P R))
    (fun x => finBasis k (R.A x)) lin e S

/-- Theorem 11.8. List all reidentifications of any two repairs,
using the same edge space and the actual vertex labels in (11.4). -/
def arrows (fin : K.IsFinite) {S : Finset L.Candidate}
    (a b : Repair H L S) : Fintype (a ⟶ b) := by
  letI := global0_finite k L.P R fin
  letI := global1_finite k L.P R fin
  exact GlobalList.homFromBases (finBasis k (G0 k L.P R)) (finBasis k (G1 k L.P R)) lin a b

/-- The dual support test and the direct finite listing of solutions
select exactly the same scopes. -/
theorem direct (S : Finset L.Candidate) :
    letI := objects k L R lin e fin S
    S ∈ (lists k L R lin e fin).1 ↔ (Finset.univ : Finset (Repair H L S)).Nonempty := by
  letI := objects k L R lin e fin S
  rw [(lists_spec k L R lin e fin S).1]
  exact ⟨fun ⟨a⟩ => ⟨a, Finset.mem_univ _⟩, fun ⟨a, _⟩ => ⟨a⟩⟩

end SHIGURE.Ariadne.WitnessList
