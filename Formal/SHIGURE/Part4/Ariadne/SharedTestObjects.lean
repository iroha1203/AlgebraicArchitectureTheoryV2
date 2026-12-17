import Formal.SHIGURE.Part4.Ariadne.SharedTestEquality

/-! # The two finite tests on objects of (11.8) -/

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
include sep

/-- Theorem 11.7, step 5. A candidate has one scope decision across the
cover, and every occurrence of a forbidden name is checked. -/
theorem allowed_iff [Fintype (Candidates C)] (S : Set L.Candidate) [DecidablePred (· ∈ S)]
    (a : ∀ i, (C i).Obj) :
    allowed C rows S a = true ↔ ∀ i, (C i).Allowed S (a i) := by
  rw [allowed, decide_eq_true_eq]
  constructor
  · intro h i d hd hn
    exact (null_iff rows sep d.val.2.1 _).mp ((h ⟨i, d, hd⟩).resolve_left hn)
  · rintro h ⟨i, d, hd⟩
    by_cases hs : d ∈ S
    · exact .inl hs
    · exact .inr ((null_iff rows sep d.val.2.1 _).mpr (h i d hd hs))

/-- Theorem 11.7, step 5. On the given finite overlaps, equality of
public values in the supplied coordinates is strict edge agreement. -/
theorem edges_iff [Fintype (Edges C)] (a : ∀ i, (C i).Obj) :
    edges C rows a = true ↔ Agree C a := by
  rw [edges, decide_eq_true_eq]
  constructor
  · intro h i j d hi hj
    exact (same rows sep d.2.1 _ _).mp (h ⟨i, j, d, hi, hj⟩)
  · rintro h ⟨i, j, d, hi, hj⟩
    exact (same rows sep d.2.1 _ _).mpr (h i j d hi hj)

end SHIGURE.Ariadne.SharedTest
