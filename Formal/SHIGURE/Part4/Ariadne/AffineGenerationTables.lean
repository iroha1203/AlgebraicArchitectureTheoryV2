import Formal.SHIGURE.Part4.Ariadne.AffineGenerationFinite
import Formal.SHIGURE.Part4.Ariadne.AffineGenerationTests
import Formal.SHIGURE.Part4.Ariadne.AffineRealMoves
import Formal.SHIGURE.Part4.Ariadne.WitnessListInput

/-! # Finite-field recovery from value tables in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable (T : Edge V → A → A)
variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
  (D : Layout K) (S : Set D.Candidate)

variable [FiniteDimensional k A] [Fintype k] (fin : K.IsFinite)

/-- Given a finite presentation and finite field, choose enumerations
of names and values once. The actual tests of each proposed row use
only the finite tables, the specified translations and memberships. -/
def tableRepairs : Fintype (Repair (frame L R K c align) D S) := by
  classical
  letI := domain (A := A) k
  letI := fin.edges
  letI := fin.faces
  letI := Fintype.ofFinite (Edge V)
  letI := Fintype.ofFinite K.F
  letI := rowList (table ∘ R) K c D S
  exact Fintype.ofEquiv _ (repairRows L R K c align D S).symm

/-- Evaluate every candidate vertex assignment, then recover the
actual reidentifications from the passing table entries. -/
def tableArrows (P Q : Repair (frame L R K c align) D S) : Fintype (P ⟶ Q) := by
  classical
  letI := domain (A := A) k
  letI := fin.edges
  letI := fin.vertices
  letI := Fintype.ofFinite (Edge V)
  letI := Fintype.ofFinite V
  letI := moveList (table ∘ R) K D (repairRows L R K c align D S P).val
    (repairRows L R K c align D S Q).val
  exact Fintype.ofEquiv _ (moveEquiv L R K c align D S P Q).symm

variable [DecidableEq k] (fixed : ∀ f ∈ D.P.faces, faceDefect (table ∘ R) K c f = 0)

/-- The directly evaluated row tests and the dual enumeration of
Theorem 11.8 return the same repairable and minimal scopes. -/
theorem table_lists (s : Finset D.Candidate) :
    letI := finite L R
    letI := tableRepairs L R K c align D s fin
    let W := WitnessList.lists k D (selection L R) (scalar L R)
      ((fixed_iff_faceDefect_eq_zero L R K c align D.P).mpr fixed) fin
    (s ∈ W.1 ↔ (Finset.univ : Finset (Repair (frame L R K c align) D s)).Nonempty) ∧
    (s ∈ W.2 ↔ Minimal (fun U => Nonempty (Rows (table ∘ R) K c D U)) (s : Set D.Candidate)) := by
  letI := finite L R
  letI := tableRepairs L R K c align D s fin
  have spec := WitnessList.lists_spec k D (selection L R) (scalar L R)
    ((fixed_iff_faceDefect_eq_zero L R K c align D.P).mpr fixed) fin s
  have eq := funext fun U => propext (repairRows L R K c align D U).nonempty_congr
  exact ⟨spec.1.trans ⟨fun ⟨a⟩ => ⟨a, Finset.mem_univ a⟩, fun ⟨a,_⟩ => ⟨a⟩⟩,
    by rw [← eq]; exact spec.2⟩

end SHIGURE.Ariadne.AffineTower
