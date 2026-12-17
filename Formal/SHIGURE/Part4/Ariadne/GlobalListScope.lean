import Formal.SHIGURE.Part4.Ariadne.GlobalListData

/-! # Testing all forbidden global candidate coordinates in Theorem 11.7 -/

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
variable [DecidableEq k] [Fintype L.Candidate] (S : Set L.Candidate) [DecidablePred (· ∈ S)]
  (rows : ∀ x, List (R.A x →ₗ[k] k))
  (sep : ∀ x (a b : R.A x), (∀ f ∈ rows x, f a = f b) → a = b)
include sep

/-- Step 5. The finite permission test imposes precisely the extra
conditions of (11.4) on an already relative edge correction. -/
theorem permitted_iff (a : G1 k L.P R) :
    permitted S rows a = true ↔ a.val ∈ L.C1 R S := by
  rw [permitted, decide_eq_true_eq]
  refine ⟨fun h => ⟨a.property, fun d hd => ?_⟩, fun h d => ?_⟩
  · exact (SharedTest.null_iff rows sep _ _).mp ((h d).resolve_left hd)
  · by_cases hd : d ∈ S
    · exact Or.inl hd
    · exact Or.inr ((SharedTest.null_iff rows sep _ _).mpr (h.2 d hd))

end SHIGURE.Ariadne.GlobalList
