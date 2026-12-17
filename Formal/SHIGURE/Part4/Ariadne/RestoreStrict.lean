import Formal.SHIGURE.Part4.Ariadne.RestoreData
import Formal.SHIGURE.Part4.Ariadne.UnifyValues

/-! # Candidate values in the strict composition of Theorem 11.8 -/

namespace SHIGURE.Ariadne.Restore
open CategoryTheory Quiver Assembly
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B₀ : Type i} [Category.{j} B₀] {T : Type m} [Category.{n} T]
  {p : E ⥤ B₀} {q : B₀ ⥤ T} {X : V → E}
  {K : Cells.{u,v,s,r} V}
  (k : Type o) [Field k]
  (L : Layout K) (R : Selection p q X) [∀ x, Module k (R.A x)]
  {H : Frame K R} (y : ∀ d : L.Candidate, R.A d.val.2.1)
  (S : Set L.Candidate) {J : Type l} (C : J → Chart k L H)

/-- Theorem 11.8, equality of the two projections onto candidate values.
The charts of Theorem 11.7 expose shared edges, and the closed cover
lets us read each candidate in a member containing it. -/
theorem strict_iff (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
    (cover : Closed.Covers (fun i => (C i).U)) :
    Nonempty (WithValues L R (H := H) y S) ↔
      ∃ a : Glue C S, ∀ (i : J) (d : L.Candidate) (hd : d.val ∈ (C i).U.edges),
        (C i).value (a.point i) ⟨d.val, hd⟩ = y d := by
  constructor
  · rintro ⟨A⟩
    refine ⟨Unify.family C outside A.val, ?_⟩
    intro i d hd
    exact (Unify.candidate (C i) A.val d hd).trans (A.property d)
  · rintro ⟨a, ha⟩
    refine ⟨⟨(Unify.recover C outside cover S).obj a, ?_⟩⟩
    intro d
    obtain ⟨i, hd⟩ := cover.edges d.val
    exact (Unify.recover_candidate C outside cover a i d hd).trans (ha i d hd)

end SHIGURE.Ariadne.Restore
