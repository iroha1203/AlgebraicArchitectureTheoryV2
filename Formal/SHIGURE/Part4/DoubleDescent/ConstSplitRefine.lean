import Formal.SHIGURE.Part4.DoubleDescent.ConstSplitRead

/-!
# Common Zariski refinements for the copying argument in §10.1

## Implementation notes

For each point, intersect the images of the charts chosen there by the
individual covers. Indexing by points keeps the new cover in the universe
of the base even when the finite family of declarations lives in a higher
universe. Indexing by all tuples of charts would raise that universe.
Finiteness is needed only for openness of the intersection.
-/

noncomputable section
namespace SHIGURE.ConstSplit
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v
variable {S : Scheme.{u}} {I : Type v} [Finite I] (C : I → Scheme.OpenCover.{u} S)

/-- The §10.1 neighborhood on which every selected chart is available. -/
def commonOpen (s : S) : S.Opens :=
  ⟨⋂ i, Set.range ((C i).f ((C i).idx s)),
    isOpen_iInter_of_finite fun i =>
      IsOpenImmersion.isOpen_range ((C i).f ((C i).idx s))⟩

/-- Membership in the §10.1 intersection tests each original chart. -/
theorem mem_commonOpen_iff (s t : S) :
    t ∈ commonOpen C s ↔ ∀ i, t ∈ Set.range ((C i).f ((C i).idx s)) :=
  Set.mem_iInter

/-- With no declarations to split in §10.1 every neighborhood is the whole base. -/
theorem commonOpen_eq_top [IsEmpty I] (s : S) : commonOpen C s = ⊤ := by
  apply top_unique
  intro t _
  exact (mem_commonOpen_iff C s t).mpr fun i => isEmptyElim i

/-- One cover for all declarations of §10.1. Each point belongs to its
own neighborhood because the selected charts all contain it. -/
def commonCover : Scheme.OpenCover.{u} S :=
  S.openCoverOfIsOpenCover (commonOpen C) (by
    apply top_unique
    intro s _
    exact Opens.mem_iSup.mpr ⟨s, (mem_commonOpen_iff C s s).mpr fun i => (C i).covers s⟩)

/-- The image inclusion used to lift a §10.1 common chart through each
selected open immersion. -/
theorem commonCover_range_subset (s : S) (i : I) :
    Set.range ((commonCover C).f s) ⊆ Set.range ((C i).f ((C i).idx s)) := by
  change Set.range (commonOpen C s).ι ⊆ _
  rw [Scheme.Opens.range_ι]
  intro t ht
  exact (mem_commonOpen_iff C s t).mp ht i

/-- The §10.1 refinement as a morphism of covers. Its `h₀` pulls a splitting
back to each common chart and `w₀` identifies the composite map to the base. -/
def commonRefinement (i : I) : commonCover C ⟶ C i where
  s₀ := (C i).idx
  h₀ s := IsOpenImmersion.lift ((C i).f ((C i).idx s)) ((commonCover C).f s)
    (commonCover_range_subset C s i)
  w₀ s := IsOpenImmersion.lift_fac _ _ (commonCover_range_subset C s i)

end SHIGURE.ConstSplit
