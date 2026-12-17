import Formal.SHIGURE.Part4.Ariadne.GapClass

/-! # Projection to relative cohomology in Example 11.18

## Implementation notes

Use the class map of the actual complex so that the prescribed defect and
the overlap difference use the same representatives as in Theorem 11.6.
A separate quotient of the coordinate group would require transporting
both classes back to this cohomology group.
-/

noncomputable section
namespace SHIGURE.Ariadne.ParallelEdges
open CategoryTheory Gap

variable (C : CochainComplex Ab.{0} ℕ) (n : ℕ)

/-- Representative lemma for `Gap.cls` in Example 11.18. The projection from
cycles is epi even in the local complexes with a nonzero differential. -/
theorem class_surjective (q : C.homology n) :
    ∃ (x : C.X n) (h : C.d n (n + 1) x = 0), Gap.cls C n x h = q := by
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective (C.homologyπ n)).mp inferInstance q
  have h : C.d n (n + 1) (C.iCycles n z) = 0 :=
    ConcreteCategory.congr_hom (C.iCycles_d n (n + 1)) z
  refine ⟨C.iCycles n z, h, ?_⟩
  refine Eq.trans (congrArg (fun t : C.cycles n => C.homologyπ n t) ?_) hz
  apply (AddCommGrpCat.mono_iff_injective (C.iCycles n)).mp inferInstance
  exact C.i_cyclesMk (C.iCycles n z) (n + 1) ((ComplexShape.up ℕ).next_eq' rfl) h

variable (h : ∀ x : C.X n, C.d n (n + 1) x = 0)

/-- Additive projection in Example 11.18. The absence of triples globally
and of faces on the overlap makes every cochain in the respective degree a cycle. -/
def classMap : C.X n →+ C.homology n :=
  AddMonoidHom.mk' (fun x => Gap.cls C n x (h x)) fun x y => by
    let z : C.X n → C.cycles n := fun t =>
      C.cyclesMk t (n + 1) ((ComplexShape.up ℕ).next_eq' rfl) (h t)
    have read (t : C.X n) : (C.iCycles n).hom (z t) = t :=
      C.i_cyclesMk t (n + 1) ((ComplexShape.up ℕ).next_eq' rfl) (h t)
    have add : z (x + y) = z x + z y := by
      apply (AddCommGrpCat.mono_iff_injective (C.iCycles n)).mp inferInstance
      change (C.iCycles n).hom (z (x + y)) = (C.iCycles n).hom (z x + z y)
      rw [map_add, read, read, read]
    exact (congrArg (C.homologyπ n).hom add).trans (map_add (C.homologyπ n).hom _ _)

/-- In the degrees of Example 11.18 where the outgoing differential vanishes,
every class can be read from the cochain coordinates via `classMap`. -/
theorem classMap_surjective : Function.Surjective (classMap C n h) := by
  intro q
  obtain ⟨x, _, hx⟩ := class_surjective C n q
  exact ⟨x, hx⟩

end SHIGURE.Ariadne.ParallelEdges
