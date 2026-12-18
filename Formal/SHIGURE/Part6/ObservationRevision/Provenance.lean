import Formal.SHIGURE.Part6.ObservationRevision.Candidates

/-! # Verification and transversals (Theorem 19.11)

## Implementation notes

First characterize support without assuming joint consistency. The
nonempty conjunct is indispensable because hitting every edge can
eliminate all completions. Joint consistency then discharges the same
conjunct for every subset. After verification, only the adopted records
and the trusted ones have to remain in force.
-/

namespace SHIGURE.Observation.Candidates
universe u v
variable {σ : Signature.{u}} {F : Frame σ} {ι : Type v}
  (D : Candidates F ι) (p : World F → Prop) (v : Bool)

/-- With potentially incompatible candidates, test each selection separately. -/
theorem supports_iff_nonempty_hits (S : Set ι) :
    D.Supports p v S ↔ (D.select S).Comp.Nonempty ∧ Hits (D.edges p v) S := by
  rw [D.supports_iff, hits_iff]
  apply and_congr_right'
  constructor
  · intro h E hE
    obtain ⟨w, hw, hn, rfl⟩ := (D.mem_edges _ _ _).mp hE
    by_contra hm
    apply hn
    apply h w
    refine (D.mem_select S w).mpr ⟨hw, fun i hi => ?_⟩
    exact Classical.byContradiction fun he => hm ⟨i, he, hi⟩
  · intro h w hw
    obtain ⟨ht, hs⟩ := (D.mem_select _ _).mp hw
    by_contra hn
    obtain ⟨i, hi, his⟩ := h _ ((D.mem_edges p v _).mpr ⟨w, ht, hn, rfl⟩)
    exact hi (hs i his)

/-- Joint consistency supplies the witness even after arbitrary withdrawals. -/
theorem supports_iff_hits (ok : (D.select Set.univ).Comp.Nonempty) (S) :
    D.Supports p v S ↔ Hits (D.edges p v) S :=
  (D.supports_iff_nonempty_hits _ _ S).trans
    (and_iff_right (ok.mono (D.adds (Set.subset_univ _)).subset))

/-- The minimum provenance supports, ordered by inclusion, are the minimal transversals. -/
theorem minimal_iff_hits (ok : (D.select Set.univ).Comp.Nonempty) (S) :
    Minimal (D.Supports p v) S ↔ Minimal (Hits (D.edges p v)) S := by
  rw [show D.Supports p v = Hits (D.edges p v) from
    funext fun J => propext (D.supports_iff_hits p v ok J)]

/-- An empty edge is precisely a bad completion satisfying every candidate. -/
theorem empty_edge_iff :
    ∅ ∈ D.edges p v ↔ ∃ w ∈ (D.select Set.univ).Comp, ¬ (target v).Allows (p w) := by
  rw [D.mem_edges]
  constructor
  · rintro ⟨w, hw, hn, he⟩
    refine ⟨w, (D.mem_select _ _).mpr ⟨hw, fun i _ => ?_⟩, hn⟩
    exact Classical.byContradiction fun h =>
      Set.notMem_empty i (he ▸ (show i ∈ D.disagreement w from h))
  · rintro ⟨w, hw, hn⟩
    obtain ⟨ht, hs⟩ := (D.mem_select _ _).mp hw
    exact ⟨w, ht, hn, Set.eq_empty_of_forall_notMem fun i h => h (hs i trivial)⟩

/-- Under joint consistency even the full selection fails exactly for an empty edge. -/
theorem insufficient_iff (ok : (D.select Set.univ).Comp.Nonempty) :
    ¬ D.Supports p v Set.univ ↔ ∅ ∈ D.edges p v := by
  rw [D.supports_iff_hits _ _ ok, hits_univ_iff, not_not]

/-- No state of the remaining candidates is required after adoption. -/
theorem stable {S} (hs : D.Supports p v S) {Q : Presentation F}
    (keep : (D.select S).Adds Q) (ok : Q.Comp.Nonempty) :
    value Q.Comp p = some (target v) :=
  value_of_subset _ _ p _ (target_ne v) keep.subset ok hs

/-- The criterion for a Part 1 formula at any fixed assignment. -/
theorem formula_iff (ok : (D.select Set.univ).Comp.Nonempty)
    {Γ : List σ.SortType} (φ : Formula σ Γ) (x : Assignment F.carrier Γ) (S) :
    value (D.select S).Comp (fun w => φ.Holds w.model x) = some (target v) ↔
      Hits (D.edges (fun w => φ.Holds w.model x) v) S :=
  D.supports_iff_hits _ _ ok S

end SHIGURE.Observation.Candidates
