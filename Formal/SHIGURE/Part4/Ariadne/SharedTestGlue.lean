import Formal.SHIGURE.Part4.Ariadne.SharedTestObjects

/-! # Finite recognition of the actual strict family in Theorem 11.7 -/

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
variable [DecidableEq k] (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
variable [Fintype (Edges C)] [Fintype (Candidates C)]
  (S : Set L.Candidate) [DecidablePred (· ∈ S)]

/-- Step 5. Once each member has passed its local check, these two
finite tests are all that remains for objects of (11.8). -/
def accept (a : ∀ i, (C i).Obj) : Bool :=
  allowed C rows S a && edges C rows a

include sep in
/-- Theorem 11.7, step 5. With separating rows at each vertex, the
accepted families are exactly the points of the strict composition. -/
theorem accept_iff (a : ∀ i, (C i).Obj) :
    accept C rows S a = true ↔ ∃ g : Glue C S, g.point = a := by
  rw [accept, Bool.and_eq_true, allowed_iff C rows sep, edges_iff C rows sep]
  exact ⟨fun h => ⟨⟨a, h.1, h.2⟩, rfl⟩, fun ⟨g, e⟩ => e ▸ And.intro g.allowed g.agree⟩

end SHIGURE.Ariadne.SharedTest
