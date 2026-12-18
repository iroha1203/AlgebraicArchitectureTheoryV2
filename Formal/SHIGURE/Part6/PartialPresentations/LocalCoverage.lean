import Formal.SHIGURE.Part6.PartialPresentations.FullSubstructure
import Mathlib.Data.Set.Lattice

/-! # Reference fibers and local coverage (Definition 18.13)

## Implementation notes

Read a unary reference by its Part 1 graph, so an undefined input
does not belong to any inverse image. The small and large ranges are
computed separately. The inductive predicate records exactly how the
two sets of values are formed, using finite unions (possibly empty)
and inhabited finite intersections. An external element belongs to
the intersection over an empty family, hence the latter restriction.
-/

namespace SHIGURE.Observation

universe u
variable {σ : Signature.{u}} {s : σ.SortType} {fixed : Set σ.SortType} {A B : Structure σ}

/-- A unary reference symbol in Definition 18.13, with checked input sort. -/
structure Reference (σ : Signature.{u}) (s : σ.SortType) where
  /-- A total, partial or quantity operation. -/
  op : Operation σ
  /-- The only input has the declared sort. -/
  unary : op.arity.inputs = [s]

namespace Reference
variable (p : Reference σ s)

/-- Supply the unique argument to the indicated input position. -/
def tuple (A : Structure σ) (x : A.carrier s) : Assignment A.carrier p.op.arity.inputs :=
  p.unary.symm ▸ (Assignment.cons x .empty : Assignment A.carrier [s])

/-- Taking a singleton tuple commutes with mapping the argument. -/
theorem map_tuple (f : StructureMap A B) (x : A.carrier s) :
    (p.tuple A x).map f.onSort = p.tuple B (f.onSort s x) := by
  have h {Γ : List σ.SortType} (e : Γ = [s]) :
      ((e.symm ▸ Assignment.cons x .empty : Assignment A.carrier Γ).map f.onSort) =
        (e.symm ▸ Assignment.cons (f.onSort s x) .empty : Assignment B.carrier Γ) := by
    subst Γ
    simp
  exact h p.unary

/-- Inverse image of the designated output set under the reference. -/
def fiber (A : Structure σ) (T : Set (A.carrier p.op.arity.output)) : Set (A.carrier s) :=
  {x | ∃ y ∈ T, A.Graph p.op (p.tuple A x) y}

/-- Membership in a reference fiber by its typed graph. -/
theorem mem_fiber (A : Structure σ) (T x) :
    x ∈ p.fiber A T ↔ ∃ y ∈ T, A.Graph p.op (p.tuple A x) y := Iff.rfl

end Reference
namespace FullEmbedding
variable (e : FullEmbedding fixed A B)

/-- Equation (18.5), the absence of any unknown input mapping into T. -/
def Local (p : Reference σ s) (T : Set (A.carrier p.op.arity.output)) : Prop :=
  p.fiber B (e.hom.onSort _ '' T) ⊆ Set.range (e.hom.onSort s)

/-- On a known input, the two fiber tests agree without any coverage premise. -/
theorem mem_fiber_iff (p : Reference σ s) (T : Set (A.carrier p.op.arity.output)) (x) :
    x ∈ p.fiber A T ↔ e.hom.onSort _ x ∈ p.fiber B (e.hom.onSort _ '' T) := by
  rw [Reference.mem_fiber, Reference.mem_fiber, ← p.map_tuple]
  constructor
  · rintro ⟨y, hy, hg⟩
    exact ⟨_, ⟨y, hy, rfl⟩, e.hom.map_graph p.op _ _ hg⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, hg⟩
    exact ⟨y, hy, (e.graph_iff _ _ _).mpr hg⟩

/-- The additional condition in (18.5) is precisely equality of the two fibers. -/
theorem local_iff (p : Reference σ s) (T : Set (A.carrier p.op.arity.output)) :
    e.Local p T ↔ e.hom.onSort _ '' p.fiber A T = p.fiber B (e.hom.onSort _ '' T) := by
  constructor
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (e.mem_fiber_iff p T x).mp hx
    · intro y hy
      obtain ⟨x, rfl⟩ := h hy
      exact ⟨x, (e.mem_fiber_iff p T x).mpr hy, rfl⟩
  · intro h y hy
    rw [← h] at hy
    obtain ⟨x, _, hx⟩ := hy
    exact ⟨x, hx⟩

/-- Admissible variable bounds in Theorem 18.16, paired across the inclusion. -/
inductive Covered : Set (A.carrier s) → Set (B.carrier s) → Prop
  | fiber (p : Reference σ s) (T) (h : e.Local p T) :
      Covered (p.fiber A T) (p.fiber B (e.hom.onSort _ '' T))
  | union {n : ℕ} (U : Fin n → Set (A.carrier s)) (V : Fin n → Set (B.carrier s))
      (h : ∀ i, Covered (U i) (V i)) : Covered (⋃ i, U i) (⋃ i, V i)
  | inter {n : ℕ} (U : Fin (n + 1) → Set (A.carrier s)) (V : Fin (n + 1) → Set (B.carrier s))
      (h : ∀ i, Covered (U i) (V i)) : Covered (⋂ i, U i) (⋂ i, V i)

end FullEmbedding
end SHIGURE.Observation
