import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Mathlib.Logic.Equiv.Basic

/-! # Comparing all candidates on an observation fiber

Section 20.3. The comparison acts on all inputs of the fiber at once.

## Implementation notes

We use an equivalence of the fibers only. It is immaterial whether any
other input has a counterpart, or whether the two observation codomains
agree. Transporting just one input would not suffice for an intersection.
-/

namespace SHIGURE.Query

universe u v w u' v' w'
variable {U : Type u} {B : Type v} {C : B → Type w}
  {U' : Type u'} {B' : Type v'} {C' : B' → Type w'}
  {q : U → B} {q' : U' → B'} {b : B} {b' : B'}
  {valid : ∀ b, U → C b → Prop} {valid' : ∀ b, U' → C' b → Prop}

/-- Characterization of membership after a comparison of the entire
fiber and of the available candidates. -/
theorem common_map_iff (e : {x // q x = b} ≃ {y // q' y = b'}) (f : C b ≃ C' b')
    (compatible : ∀ x c, valid b x.val c ↔ valid' b' (e x).val (f c)) (c : C b) :
    f c ∈ common q' valid' b' ↔ c ∈ common q valid b := by
  constructor
  · intro h x hx
    exact (compatible ⟨x, hx⟩ c).mpr (h _ (e ⟨x, hx⟩).property)
  · intro h y hy
    have h' : ∀ z : {y // q' y = b'}, valid' b' z.val (f c) := by
      intro z
      obtain ⟨x, rfl⟩ := e.surjective z
      exact (compatible x c).mp (h _ x.property)
    exact h' ⟨y, hy⟩

/-- The induced bijection acts by the original map on candidates,
including when there are no common candidates. -/
def commonEquiv (e : {x // q x = b} ≃ {y // q' y = b'}) (f : C b ≃ C' b')
    (compatible : ∀ x c, valid b x.val c ↔ valid' b' (e x).val (f c)) :
    common q valid b ≃ common q' valid' b' where
  toFun c := ⟨f c.val, (common_map_iff e f compatible c.val).mpr c.property⟩
  invFun c := ⟨f.symm c.val, (common_map_iff e f compatible _).mp
    (by rw [f.apply_symm_apply]; exact c.property)⟩
  left_inv c := Subtype.ext (f.symm_apply_apply c.val)
  right_inv c := Subtype.ext (f.apply_symm_apply c.val)

/-- The actual transported parameter is retained, not just nonemptiness. -/
theorem commonEquiv_apply (e : {x // q x = b} ≃ {y // q' y = b'}) (f : C b ≃ C' b')
    (compatible : ∀ x c, valid b x.val c ↔ valid' b' (e x).val (f c))
    (c : common q valid b) : (commonEquiv e f compatible c).val = f c.val := rfl

end SHIGURE.Query
