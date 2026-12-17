import Formal.SHIGURE.Part4.Ariadne.ClassifyQuotient

/-! # Passing the projection of Theorem 11.12 to cohomology

## Implementation notes

A projection on cycles need only be surjective and detect exactness.
Taking the actual quotient map keeps the image of each representative
computable, even when there is no canonical inverse at cycle level.
 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
universe a

open Cohomology
universe b c i j k
variable {A : Type a} {B : Type b} {C : Type c}
  {A' : Type i} {B' : Type j} {C' : Type k}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
  {d : A →+ B} {e : B →+ C} {d' : A' →+ B'} {e' : B' →+ C'}
  (z : ∀ x, e (d x) = 0) (z' : ∀ x, e' (d' x) = 0)
  (p : e.ker →+ e'.ker) (hp : Function.Surjective p)
  (he : ∀ x : e.ker, (∃ a, d a = x.val) ↔ ∃ b, d' b = (p x).val)

/-- Descend a surjective map on cycles that detects exactness. -/
def descend : GroupAt d e z ≃+ GroupAt d' e' z' := by
  let f : GroupAt d e z →+ GroupAt d' e' z' :=
    QuotientAddGroup.map _ _ p (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨b,hb⟩ := (he (intoCycles d e z a)).mp ⟨a,rfl⟩
      exact ⟨b, Subtype.ext hb⟩)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    obtain ⟨x,rfl⟩ := onto d e z a
    obtain ⟨y,rfl⟩ := onto d e z b
    change cls d' e' z' (p x) = cls d' e' z' (p y) at h
    rw [← sub_eq_zero, ← map_sub, zero_iff, he, map_sub, ← zero_iff d' e' z', map_sub, sub_eq_zero]
    exact h
  · intro a
    obtain ⟨x,rfl⟩ := onto d' e' z' a
    obtain ⟨y,rfl⟩ := hp x
    exact ⟨cls d e z y,rfl⟩

/-- The projection uses the prescribed map on actual representatives. -/
theorem descend_cls (x : e.ker) :
    descend z z' p hp he (cls d e z x) = cls d' e' z' (p x) := rfl

end SHIGURE.Ariadne.Subdivision
