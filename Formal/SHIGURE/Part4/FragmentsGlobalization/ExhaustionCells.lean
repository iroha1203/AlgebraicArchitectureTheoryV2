import Formal.SHIGURE.Part4.Ariadne.SectionsExtension
import Formal.SHIGURE.Part4.Ariadne.SectionsFamily
import Formal.SHIGURE.Part4.HomologicalFoundations.CountableTower

/-! # A degree of relative cochains in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open Ariadne.Piece CountableTower
variable {I : Type u} (A : I → Type v) [∀ i, AddCommGroup (A i)]
  (P : Set I) {U : ℕ → Set I} (m : Monotone U)

/-- Keep exactly the cells of the previous stage, with the original
vanishing condition on the fixed part. -/
def step (n : ℕ) : Relative A P (U (n+1)) →ₗ[ℤ] Relative A P (U n) :=
  (restrict A P (m (Nat.le_succ n))).toIntLinearMap

/-- Zero extension, including at the newly visible fixed cells,
gives surjectivity independently in each degree. -/
theorem step_onto (n : ℕ) : Function.Surjective (step A P m n) :=
  restrict_surjective A P (m (Nat.le_succ n))

/-- Relative sections satisfying all adjacent equations of Appendix C.4. -/
abbrev Sections := Limit (M := fun n => ↥(Relative A P (U n))) (step A P m)

/-- The global assignment restricts to a point of the actual kernel
of the Appendix C.4 shift difference. -/
def family : Global A P →ₗ[ℤ] Sections A P m :=
  (LinearMap.pi (fun n => (project A P (U n)).toIntLinearMap)).codRestrict _
    (fun x => (mem_limit_iff (M := fun n => ↥(Relative A P (U n))) (step A P m) _).mpr fun n =>
      (restrict_project A P (m (Nat.le_succ n)) x).symm)

/-- A coordinate of the comparison is the original relative projection. -/
theorem family_at (x : Global A P) (n : ℕ) :
    (family A P m x).val n = project A P (U n) x := rfl

end SHIGURE.Exhaustion
