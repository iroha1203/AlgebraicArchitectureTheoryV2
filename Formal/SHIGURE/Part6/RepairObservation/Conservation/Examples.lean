import Formal.SHIGURE.Part6.RepairObservation.Conservation.Conservation
import Formal.SHIGURE.Part6.RepairObservation.Conservation.Table

/-! # Reading the third column as an adaptive optimum

## Implementation notes

All entries in the tables of Example 21.18 refer to the corresponding
full defect input. The finite groups determine the ranks. Theorem 21.17
identifies the rank in the third position with the actual adaptive count
over all scalar linear forms.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
open CategoryTheory Quiver Freeze
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (S : Set L.Candidate)
open Module
variable (H : Frame K R)
variable (k : Type o) [Field k] [∀ x, Module k (R.A x)]
  (lin : ∀ (e : Edge V) (r : k) (a : R.A e.1), R.edgeRho e (r • a) = r • R.edgeRho e a)

/-- The row with three ordinary dimensions and the optimal count in extended naturals. -/
def row : ℕ × ℕ × ℕ∞ × ℕ :=
  (finrank k (Parameters L S k lin),
   finrank k (classes L H k lin Set.univ) - finrank k (classes L H k lin S),
   decisionCount L S k lin, finrank k (Values L S R))

/-- Place the finite rank into the type used by worst-case counts. -/
def withCount (r : Figures) : ℕ × ℕ × ℕ∞ × ℕ := (r.1, r.2.1, r.2.2.1, r.2.2.2)

/-- An entire row records the true optimum of the free linear query problem. -/
theorem row_eq [Finite (L.C1 R Set.univ)] :
    row L S H k lin = withCount (dimensions L S H k lin) := by
  letI : Finite (edges L (R := R) k Set.univ) := ‹Finite (L.C1 R Set.univ)›
  unfold row
  rw [decision_count]
  rfl

/-- Apply the rank-to-count identification to all scopes in a table. -/
theorem rows [Finite (L.C1 R Set.univ)] (a b : L.Candidate) {r₀ r₁ r₂ r₃ : Figures}
    (h : four a b (fun T => dimensions L T H k lin) = (r₀, r₁, r₂, r₃)) :
    four a b (fun T => row L T H k lin) =
      (withCount r₀, withCount r₁, withCount r₂, withCount r₃) := by
  rw [funext (fun T => row_eq L T H k lin)]
  exact congrArg (fun r : Figures × Figures × Figures × Figures =>
    (withCount r.1, withCount r.2.1, withCount r.2.2.1, withCount r.2.2.2)) h

end SHIGURE.Ariadne.Conservation
