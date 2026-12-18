import Formal.SHIGURE.Part6.PartialPresentations.BoundedLaw
import Formal.SHIGURE.Part6.PartialPresentations.ExternalWitness
import Formal.SHIGURE.Part6.PartialPresentations.FullTerms

/-! # Keeping the witness in the covered fiber (Theorem 18.16)

## Implementation notes

Use exactly the inclusion and the Law of Example 18.15. Restricting
both input and witness to the identity fiber at a prevents the new
witness from resolving the original counterexample. With the whole
two-point range there can be no derivation of coverage.
-/

namespace SHIGURE.Observation.ExternalWitness

/-- There is no embedding in the other direction on these carriers. -/
theorem no_reverse : ¬ Nonempty (FullEmbedding ∅ large small) := by
  rintro ⟨e⟩
  exact Bool.false_ne_true (e.injective () (Subsingleton.elim _ _))

/-- The original conclusion does not meet the syntactic condition of Proposition 18.14. -/
theorem existential_conclusion : ¬ QuantifierFree law.conclusion :=
  QuantifierFree.not_ex _

/-- A Law with a quantifier-free conclusion on these same structures. -/
def pairLaw : Law sig := ⟨[(), ()], .truth, .atom edge⟩

/-- At the old diagonal, the true antecedent and false edge test both persist. -/
theorem diagonal_failure :
    let γ : Assignment small.carrier pairLaw.context := .cons () (.cons () .empty)
    pairLaw.input.Holds large (γ.map inclusion.hom.onSort) ∧
      ¬ pairLaw.conclusion.Holds large (γ.map inclusion.hom.onSort) :=
  inclusion.counterexample_map pairLaw (.atom edge) _ trivial (fun h => h)

/-- Identity gives the singleton range in the enlarged structure. -/
theorem singleton_covered : inclusion.Covered (s := ()) Set.univ {false} := by
  have hs : (ref true).fiber small Set.univ = Set.univ := by
    ext x
    exact iff_of_true ⟨(), trivial, (small.graph_total_iff true _ _).mpr rfl⟩ trivial
  have h := FullEmbedding.Covered.fiber (ref true) Set.univ covered
  rw [← (inclusion.local_iff _ _).mp covered, hs] at h
  have he : inclusion.hom.onSort () '' Set.univ = {false} :=
    Set.ext fun _ => ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨(), trivial, Eq.symm h⟩⟩
  exact he ▸ h

/-- Theorem 18.16 applies with the same covered range at both positions. -/
theorem restricted_fails :
    ¬ boundedLaw large law (fun _ => {false}) PUnit.unit ({false}, PUnit.unit) := by
  have hc : inclusion.Covers law.conclusion (allBounds small _) ({false}, PUnit.unit) :=
    ⟨singleton_covered, trivial⟩
  have hi : inclusion.Covers law.input (allBounds small _) PUnit.unit := trivial
  intro h
  apply fails
  apply (boundedLaw_all _ _).mp
  exact (inclusion.boundedLaw_iff law (fun _ => Set.univ) (fun _ => {false})
    (fun {s} _ => by cases s; exact singleton_covered) hi hc).mpr h

/-- The unrestricted witness in Example 18.15 cannot be justified by coverage. -/
theorem no_full_witness_range :
    ¬ inclusion.Covers law.conclusion (allBounds small _) (allBounds large _) := by
  intro h
  have hu : inclusion.Covered (s := ()) Set.univ Set.univ := h.1
  obtain ⟨_, _, he⟩ := hu.lift (Set.mem_univ true)
  exact Bool.false_ne_true he

end SHIGURE.Observation.ExternalWitness
