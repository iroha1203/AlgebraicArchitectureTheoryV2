import Formal.SHIGURE.Part4.FragmentsGlobalization.QueryMerge

/-! # Per-input finite support profiles in Section 13.1 -/

noncomputable section
namespace SHIGURE.Queries
universe u v w t r z
namespace Profile

variable {K : Type u} {E : K → Type v} {I : Type w} {X : Type t} {J : Type r}
  {S : I → Set K} (cov : ∀ k, ∃ i, k ∈ S i) (a : ∀ i, Sheet E (S i))
  (agree : ∀ i j k (p : k ∈ S i) (q : k ∈ S j), a i k p = a j k q)
  (key : X → J → K) (active : ∀ k, E k → Prop)

/-- Record a finite set for every input. The set bounds the active
coordinates on all the sheets, with no uniform bound across inputs. -/
def fits (D : X → Finset J) : Prop :=
  ∀ i x j (h : key x j ∈ S i), active (key x j) (a i _ h) → j ∈ D x

include agree in
/-- A prescribed profile works globally exactly when it works for
all recorded entries. This equality refers to the same profile. -/
theorem fits_iff (D : X → Finset J) :
    fits a key active D ↔
      ∀ x j, active (key x j) (merge cov a (key x j)) → j ∈ D x := by
  constructor
  · intro f x j
    obtain ⟨i,h⟩ := cov (key x j)
    rw [merge_at cov a agree i _ h]
    exact f i x j h
  · intro f i x j h
    have b := f x j
    rw [merge_at cov a agree i _ h] at b
    exact b

include agree in
/-- Finite support in the merged record is equivalent to existence
of compatible finite profiles, one for each input. -/
theorem finite_iff :
    (∀ x, Set.Finite {j | active (key x j) (merge cov a (key x j))}) ↔
      ∃ D, fits a key active D := by
  constructor
  · intro h
    refine ⟨fun x => (h x).toFinset,(fits_iff cov a agree key active _).mpr ?_⟩
    exact fun x j hj => (h x).mem_toFinset.mpr hj
  · rintro ⟨D,h⟩ x
    exact (D x).finite_toSet.subset (fun j hj => (fits_iff cov a agree key active D).mp h x j hj)

end Profile

end SHIGURE.Queries
