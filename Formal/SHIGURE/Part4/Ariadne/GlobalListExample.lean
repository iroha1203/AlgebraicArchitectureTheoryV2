import Formal.SHIGURE.Part4.Ariadne.GlobalListObjects
import Formal.SHIGURE.Part4.Ariadne.SharedTestExample

/-! # Changing permissions on the direct enumeration of two loops -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample Space GlobalList
universe u
variable (k : Type u) [Field k] [DecidableEq k] [Fintype layout.Candidate]
  [Fintype (G1 k layout.P (selection (Multiplicative k)))]
  (ys : List (G2 k layout.P (selection (Multiplicative k)) →ₗ[k] k))
  (sy : ∀ y y' : G2 k layout.P (selection (Multiplicative k)),
    (∀ f ∈ ys, f y = f y') → y = y')
include sy

/-- Step 5. A nonzero correction of the right loop solves the actual
face equation. Removing the candidate from the scope excludes
this entry from the list at the same right hand side. -/
theorem right_list (g : Multiplicative k) (hg : g ≠ 1) :
    let v : G1 k layout.P (selection (Multiplicative k)) := ⟨rightOnly g, discarded g⟩
    v ∈ solutions Set.univ (scalarRows k) ys (scalar_linear k) (fixed_loop g) ∧
      v ∉ solutions ∅ (scalarRows k) ys (scalar_linear k) (fixed_loop g) := by
  intro v
  have h := fun (S : Set layout.Candidate) [DecidablePred (· ∈ S)] =>
    mem_solutions S (scalarRows k) (scalar_separates k) ys sy (scalar_linear k) (fixed_loop g) v
  exact ⟨(h Set.univ).mpr ⟨permitted g, right_equation g⟩,
    fun he => forbidden g hg ((h ∅).mp he).1⟩

end SHIGURE.Ariadne.ReferenceExample
