import Formal.SHIGURE.Part4.Ariadne.SharedTestData
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sets

/-! # Generating the finite comparison indices from the closed cover -/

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
variable [Fintype J]

/-- Theorem 11.7, step 5. Use the candidate names and edge lists of the
given cover to generate the permission test inventory before choosing S. -/
def candidateTasks [Fintype L.Candidate] [∀ i, DecidablePred (· ∈ (C i).U.edges)] :
    Fintype (Candidates C) := by
  letI (i : J) : DecidablePred (fun d : L.Candidate => d.val ∈ (C i).U.edges) :=
    fun d => inferInstanceAs (Decidable (d.val ∈ (C i).U.edges))
  exact inferInstance

/-- Step 5. Filtering the original edge names by both memberships
generates exactly the edge comparisons of the finite closed cover. -/
def edgeTasks [Fintype (Edge V)] [∀ i, DecidablePred (· ∈ (C i).U.edges)] :
    Fintype (Edges C) := by
  letI (i j : J) : DecidablePred (· ∈ (C i).U.edges ∩ (C j).U.edges) :=
    fun d => inferInstanceAs (Decidable (d ∈ (C i).U.edges ∧ d ∈ (C j).U.edges))
  exact inferInstance

/-- Step 5. Filter the vertex names directly so isolated vertices also
produce tasks on the finite cover. -/
def vertexTasks [Fintype V] [∀ i, DecidablePred (· ∈ (C i).U.vertices)] :
    Fintype (Vertices C) := by
  letI (i j : J) : DecidablePred (· ∈ (C i).U.vertices ∩ (C j).U.vertices) :=
    fun x => inferInstanceAs (Decidable (x ∈ (C i).U.vertices ∧ x ∈ (C j).U.vertices))
  exact inferInstance

end SHIGURE.Ariadne.SharedTest
