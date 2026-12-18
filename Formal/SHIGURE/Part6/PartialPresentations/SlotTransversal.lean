import Formal.SHIGURE.Part6.PartialPresentations.SlotSupport
import Mathlib.Order.Minimal

/-! # Sufficient slots as transversals (Theorem 18.12)

## Implementation notes

The observation image is the domain of the factor, since extending it to
unrealized tuples would lose uniqueness. Choosing a representative of each
realized tuple works even for an empty completion family. The order on sets
gives inclusion minimality directly, without a cardinality comparison or
finiteness of the slot type.
-/

namespace SHIGURE.Observation

universe u v
variable {σ : Signature.{u}} {F : Frame σ} {P : Presentation F} {Z : Type v}

/-- The full set is a transversal precisely when there is no empty edge.
This is the general `Hits` criterion for the obstruction in Theorem 18.12. -/
theorem hits_univ_iff {ι : Type u} (edges : Set (Set ι)) :
    Hits edges Set.univ ↔ ∅ ∉ edges := by
  rw [hits_iff]
  constructor
  · intro h he
    obtain ⟨i, hi, _⟩ := h ∅ he
    exact Set.notMem_empty i hi
  · intro h e he
    obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr (show e ≠ ∅ from fun h' => h (h' ▸ he))
    exact ⟨i, hi, Set.mem_univ i⟩

variable (p : ↥P.Comp → Z) (J : Set F.Slot)

/-- Theorem 18.12. A pair with distinct outputs must differ at a chosen slot,
and every disagreement set in (18.4) arises from such a pair. -/
theorem sufficient_iff_hits :
    Sufficient p J ↔ Hits (differences p) J := by
  rw [sufficient_iff, hits_iff]
  constructor
  · intro h e he
    obtain ⟨a, b, hab, rfl⟩ := (mem_differences p e).mp he
    by_contra hmiss
    apply hab (h a b ?_)
    intro i hi
    by_contra hne
    exact hmiss ⟨i, hne, hi⟩
  · intro h a b hagree
    by_contra hab
    have he := (mem_differences p _).mpr ⟨a, b, hab, rfl⟩
    obtain ⟨i, hne, hi⟩ := h _ he
    exact hne (hagree i hi)

/-- Theorem 18.12. Sufficiency makes the output assigned to an observed tuple
independent of the completion chosen to realize it. -/
theorem sufficient_iff_existsUnique_factor :
    Sufficient p J ↔ ∃! g : Set.range (observe (P := P) J) → Z,
      g ∘ Set.rangeFactorization (observe J) = p := by
  constructor
  · intro h
    let g := p ∘ Set.rangeSplitting (observe (P := P) J)
    have hg : g ∘ Set.rangeFactorization (observe J) = p := by
      funext a
      exact h _ a (Set.apply_rangeSplitting _ (Set.rangeFactorization (observe J) a))
    exact ⟨g, hg, fun _ hk =>
      Set.rangeFactorization_surjective.injective_comp_right (hk.trans hg.symm)⟩
  · rintro ⟨g, hg, _⟩ a b hab
    rw [← hg]
    exact congrArg g (Set.rangeFactorization_eq_rangeFactorization_iff a b |>.mpr hab)

/-- Theorem 18.12. The pointwise test identifies both predicates on the full
inclusion order, so it also identifies their minimal elements. -/
theorem minimal_sufficient_iff_minimal_hits :
    Minimal (Sufficient p) J ↔ Minimal (Hits (differences p)) J := by
  rw [show Sufficient p = Hits (differences p) from
    funext fun K => propext (sufficient_iff_hits p K)]

/-- Theorem 18.12 for constant output. The empty set suffices and is contained
in every other sufficient set. -/
theorem minimal_sufficient_iff_eq_empty_of_constant (h : ∀ a b, p a = p b) :
    Minimal (Sufficient p) J ↔ J = ∅ := by
  have h0 : Sufficient p ∅ := fun a b _ => h a b
  constructor
  · exact fun hJ => hJ.eq_of_ge h0 (Set.empty_subset J)
  · rintro rfl
    exact ⟨h0, fun _ _ _ => Set.empty_subset _⟩

/-- Theorem 18.12. An empty edge witnesses exactly the failure to determine
the output even after observing every slot. -/
theorem empty_mem_differences_iff_not_sufficient_univ :
    ∅ ∈ differences p ↔ ¬ Sufficient p Set.univ := by
  rw [sufficient_iff_hits, hits_univ_iff, not_not]

end SHIGURE.Observation
