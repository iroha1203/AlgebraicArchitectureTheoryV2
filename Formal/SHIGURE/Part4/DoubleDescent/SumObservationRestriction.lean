import Formal.SHIGURE.Part4.DoubleDescent.SumObservationNative

/-! # Retaining the two positions of the Chapter 2 observation in Example 10.9

## Implementation notes

Test all possible readers on the retained positions. Even another
function taking the same output values could not recover a dropped
input from a nontrivial group. For sufficiency use the actual two
positions and the surjectivity of restricting tuples of group elements.
-/

namespace SHIGURE.SumObservation
open StateObservation
universe u
variable {A : Type u} [AddGroup A]

/-- A tuple with two prescribed entries is already the full state. -/
theorem pair_read (e : (joint A).product.Values (state A).carrier) :
    pair (A := A) (e (first A), e (second A)) = e := by
  funext ⟨s,i⟩
  change Var [Name.x,Name.y] s at i
  cases i with
  | here => rfl
  | there j =>
    cases j with
    | here => rfl
    | there k => exact nomatch k

/-- An actual restricted reader must see every input of the sum. -/
theorem required [Nontrivial A] (kept : Set (joint A).product.Index)
    {g : ((joint A).product.restrict kept).Values (state A).carrier → (joint A).Output}
    (h : (joint A).RespectsRestriction kept g) :
    first A ∈ kept ∧ second A ∈ kept := by
  obtain ⟨z,hz⟩ := exists_ne (0 : A)
  have test (p : A × A) (hp : ∀ i : kept, pair p i.val = pair ((0 : A),0) i.val) :
      p.1 + p.2 = 0 := by
    have eq := (h.1 (pair p)).symm.trans
      ((congrArg g (funext hp)).trans (h.1 (pair ((0 : A),0))))
    exact eq.trans (zero_add (0 : A))
  constructor
  · by_contra hn
    apply hz
    refine (add_zero z).symm.trans (test (z,0) ?_)
    rintro ⟨⟨s,i⟩, hi⟩
    cases i with
    | here => exact (hn hi).elim
    | there j =>
      cases j with
      | here => rfl
      | there k => exact nomatch k
  · by_contra hn
    apply hz
    refine (zero_add z).symm.trans (test (0,z) ?_)
    rintro ⟨⟨s,i⟩, hi⟩
    cases i with
    | here => rfl
    | there j =>
      cases j with
      | here => exact (hn hi).elim
      | there k => exact nomatch k

/-- Keeping both inputs suffices even for a one-element group. -/
theorem can_read (kept : Set (joint A).product.Index)
    (hx : first A ∈ kept) (hy : second A ∈ kept) :
    ∃ g, (joint A).RespectsRestriction kept g := by
  refine ⟨fun e => observe (A := A) (e ⟨first A,hx⟩, e ⟨second A,hy⟩), fun _ => rfl, Or.inl ?_⟩
  exact (joint A).restriction_surjective_of_nonempty kept ⟨pair ((0 : A),0)⟩

/-- For a nontrivial group the two inputs are also necessary. -/
theorem can_read_iff [Nontrivial A] (kept : Set (joint A).product.Index) :
    (∃ g, (joint A).RespectsRestriction kept g) ↔ first A ∈ kept ∧ second A ∈ kept :=
  ⟨fun ⟨_,h⟩ => required kept h, fun ⟨hx,hy⟩ => can_read kept hx hy⟩

end SHIGURE.SumObservation
