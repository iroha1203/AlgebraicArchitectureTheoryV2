import Formal.SHIGURE.Part6.PartialPresentations.LocalCoverage
import Mathlib.Data.Set.Lattice.Image

/-! # Variable and input ranges under local coverage (Theorem 18.16)

## Implementation notes

Direct images express equality of ranges across the two carriers.
Images under injections commute with intersections indexed by a nonempty type,
so the intersection step needs no surjectivity on the whole carrier.
The product uses Part 1 assignments to keep separate bounds for distinct
variables of the same sort. Each lift uses a value of the given target
assignment, which avoids any assumption of inhabited carriers.
-/

namespace SHIGURE.Observation.FullEmbedding

universe u
variable {σ : Signature.{u}} {fixed : Set σ.SortType} {A B : Structure σ}

namespace Covered
variable {e : FullEmbedding fixed A B} {s : σ.SortType}
    {U : Set (A.carrier s)} {V : Set (B.carrier s)}

/-- The empty union in Theorem 18.16 gives a covered range at every sort. -/
theorem empty : e.Covered (s := s) ∅ ∅ := by
  simpa only [Set.iUnion_of_empty] using
    (Covered.union (e := e) (s := s) (n := 0) (fun _ => ∅) (fun _ => ∅)
      (fun i => Fin.elim0 i))

/-- Theorem 18.16 for one variable, by closure of (18.5) under the range constructors. -/
theorem image_eq (h : e.Covered U V) : e.hom.onSort s '' U = V := by
  induction h with
  | fiber p T h => exact (e.local_iff p T).mp h
  | union U V _ ih => simp only [Set.image_iUnion, ih]
  | inter U V _ ih =>
    rw [Set.InjOn.image_iInter_eq (e.injective s).injOn]
    simp only [ih]

/-- In Theorem 18.16 the embedding preserves and reflects membership
in a covered range. -/
theorem mem_iff (h : e.Covered U V) (x : A.carrier s) :
    x ∈ U ↔ e.hom.onSort s x ∈ V := by
  rw [← h.image_eq, ← Set.mem_preimage, Set.preimage_image_eq U (e.injective s)]

/-- Reflect an existential witness from a covered range in Theorem 18.16. -/
theorem lift (h : e.Covered U V) {y : B.carrier s} (hy : y ∈ V) :
    ∃ x ∈ U, e.hom.onSort s x = y := by
  rw [← h.image_eq] at hy
  exact hy

end Covered

/-- Theorem 18.16 for Law inputs. Coverage of each variable gives equality
of the products, including the product over an empty context. -/
theorem product_image_eq (e : FullEmbedding fixed A B) {Γ : List σ.SortType}
    (U : ∀ {s}, Var Γ s → Set (A.carrier s)) (V : ∀ {s}, Var Γ s → Set (B.carrier s))
    (h : ∀ {s} (i : Var Γ s), e.Covered (U i) (V i)) :
    (fun γ : Assignment A.carrier Γ => γ.map e.hom.onSort) ''
      {γ | ∀ {s} (i : Var Γ s), γ i ∈ U i} =
      {δ | ∀ {s} (i : Var Γ s), δ i ∈ V i} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨γ, hγ, rfl⟩ s i
    exact ((h i).mem_iff (γ i)).mp (hγ i)
  · intro δ hδ
    have lifts {s} (i : Var Γ s) := (h i).lift (hδ i)
    refine ⟨⟨fun i => (lifts i).choose⟩, ?_, ?_⟩
    · exact fun i => (lifts i).choose_spec.1
    · exact Assignment.ext fun i => (lifts i).choose_spec.2

end SHIGURE.Observation.FullEmbedding
