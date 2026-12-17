import Formal.SHIGURE.Part4.Ariadne.StrictPairArrow
import Mathlib.CategoryTheory.SingleObj

/-! # Scope and arrow tests for strict composition in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.StrictPair
open CategoryTheory Limits
universe u v w t a b c d i j l m
variable {I : Type u} [Groupoid.{v} I] {I' : Type w} [Groupoid.{t} I']
  {B : Type a} [Groupoid.{b} B] {J : Type c} [Groupoid.{d} J]
  {β : I ⥤ B} {β' : I' ⥤ B} {γ : J ⥤ B}
  {P : Set I} {P' : Set I'} {Q : Set J}

/-- A single candidate with value one is forbidden exactly outside
the scope, independently of any choice of shared arrow. -/
theorem allow_one {G : Type u} [Group G] (S : Set Unit) (x : SingleObj G) :
    x ∈ allowed (fun (_ : Unit) (_ : SingleObj G) => (1 : ℕ)) S ↔ () ∈ S := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => Nat.one_ne_zero (h () hn)
  · intro h d hd
    exact (hd h).elim

/-- The two shared projections are identity functors on the same
single-object groupoid. -/
def diagonal (G : Type u) [Group G] :
    Pair (𝟭 (SingleObj G)) (𝟭 (SingleObj G)) Set.univ Set.univ :=
  ⟨SingleObj.star G, SingleObj.star G, Set.mem_univ _, Set.mem_univ _, rfl⟩

/-- Every diagonal label occurs. Two distinct labels can never pair
even though they have the same endpoints. -/
theorem labels {G : Type u} [Group G] (g h : G) :
    (∃ f : diagonal G ⟶ diagonal G, left f = g ∧ right f = h) ↔ g = h := by
  constructor
  · rintro ⟨f, rfl, rfl⟩
    have w := square f
    change (1 : G) * left f = right f * (1 : G) at w
    simpa using w
  · rintro rfl
    exact ⟨arrow g g (show (1 : G) * g = g * 1 by simp), rfl, rfl⟩

end SHIGURE.Ariadne.StrictPair
