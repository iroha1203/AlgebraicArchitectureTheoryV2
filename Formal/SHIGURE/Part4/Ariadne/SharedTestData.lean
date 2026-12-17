import Formal.SHIGURE.Part4.Ariadne.AssemblyFamily
import Mathlib.Data.Finite.Sigma

/-! # Finite tests for the strict family of Theorem 11.7, step 5

## Implementation notes

A comparison is indexed by two occurrences of the same name. Keeping
their membership proofs in the index permits evaluation on either
occurrence without extending the partial cochains. Permission tests
are indexed by candidates occurring on a member. The lists of entries
depend only on the given family, not on the scope.
-/

namespace SHIGURE.Ariadne.SharedTest
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  (C : J → Chart k L H)

/-- Theorem 11.7, step 2. All candidate occurrences, including repeated
ones, have to pass the test whenever their names are forbidden. -/
abbrev Candidates := Σ i, {d : L.Candidate // d.val ∈ (C i).U.edges}

/-- Edge comparisons of step 2 use original names on double overlaps. -/
abbrev Edges := Σ i, Σ j, ↥((C i).U.edges ∩ (C j).U.edges)

/-- Step 2 also compares vertex occurrences independently of edges. -/
abbrev Vertices := Σ i, Σ j, ↥((C i).U.vertices ∩ (C j).U.vertices)

/-- The finiteness hypotheses of Theorem 11.7 guarantee finite lists
for all three tests. This includes the empty cover and empty overlaps. -/
theorem finite [Finite J] (fin : K.IsFinite) :
    Finite (Candidates C) ∧ Finite (Edges C) ∧ Finite (Vertices C) := by
  letI := fin.vertices
  letI := fin.edges
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end SHIGURE.Ariadne.SharedTest
