import Formal.SHIGURE.Part4.Ariadne.WitnessListMinimal
import Formal.SHIGURE.Part4.Ariadne.WitnessListFinite

/-! # Applying the finite dual tests to all permission sets in Theorem 11.8

## Implementation notes

The filters operate on finite data. For the mathematical connection
choose bases for the candidate spaces and the dual once, independently
of the permission set. The presentation supplies the finite index set.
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

/-- At any base field the presentation gives a finite candidate index. -/
def indices (fin : K.IsFinite) : Fintype L.Candidate := by
  letI := fin.edges
  exact Fintype.ofFinite _

/-- Theorem 11.8. Compute the passing and the minimal lists using
the same dual vectors and candidate inputs. -/
def lists (fin : K.IsFinite) : Finset (Finset L.Candidate) × Finset (Finset L.Candidate) := by
  classical
  letI := indices L fin
  letI := dualList k L R lin fin
  letI := candidateList k L R
  exact (permitted k L R lin e, minimal (B k L R lin) (demand k L R lin e))

/-- Theorem 11.8. Both lists have exactly the specified meaning on
the original groupoids, including empty permission sets. -/
theorem lists_spec (S : Finset L.Candidate) :
    (S ∈ (lists k L R lin e fin).1 ↔ Nonempty (Repair H L S)) ∧
    (S ∈ (lists k L R lin e fin).2 ↔
      Minimal (fun U => Nonempty (Repair H L U)) (S : Set L.Candidate)) := by
  classical
  letI := indices L fin
  letI := dualList k L R lin fin
  letI := candidateList k L R
  exact ⟨mem_permitted k L R lin e fin S, mem_minimal k L R lin e fin S⟩

end SHIGURE.Ariadne.WitnessList
