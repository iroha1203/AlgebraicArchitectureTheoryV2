import Formal.SHIGURE.Part6.RepairObservation.Charts.Chosen

/-! # A common chart for the eight rank tests

## Implementation notes

The chart has one independent choice of pivot for each matrix, including
both augmentations. The selected pivots exist at every point. Only their
determinants and the next larger minors are retained. Thus the formulas
work over the full determinantal chart of Proposition 21.13.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
  {R : Type*} [CommRing R]

namespace Equations

variable (E : Equations R I N P H J) (t : PrimeSpectrum R)
  [Fintype N] [Fintype H]

/-- The selected minor data of Proposition 21.13 for one scope and query set.
All selections made at t are retained over the chart. -/
structure Pivots where
  /-- Selected minor of the known equations. -/
  input : Pivot I N (fiber E.L t).rank
  /-- Selected minor of the simultaneous equations. -/
  joint : Pivot (I ⊕ P) (N ⊕ H) (fiber E.M t).rank
  /-- Selected minor for choosing representatives of observations. -/
  observation : Pivot (I ⊕ J) N (fiber E.Q t).rank
  /-- Selected minor for choosing corrections. -/
  correctionBlock : Pivot P H (fiber E.D t).rank
  /-- Selected minor after adjoining the known right hand side. -/
  inputAug : Pivot I (N ⊕ Unit) (fiber (augment E.L E.s) t).rank
  /-- Selected minor after adjoining the simultaneous right hand side. -/
  jointAug : Pivot (I ⊕ P) ((N ⊕ H) ⊕ Unit) (fiber (augment E.M E.c) t).rank
  /-- A pivot of the decision matrix K. -/
  decisionBlock : Pivot (P ⊕ (I ⊕ J)) (H ⊕ N) (fiber E.K t).rank
  /-- A pivot of the vertical stack of Q and B. -/
  numericalBlock : Pivot ((I ⊕ J) ⊕ P) N (fiber (fromRows E.Q E.B) t).rank
  /-- The known equations have their specified rank at t. -/
  input_valid : input.Valid (fiber E.L t)
  /-- The simultaneous equations have their specified rank at t. -/
  joint_valid : joint.Valid (fiber E.M t)
  /-- The joint observation has its specified rank at t. -/
  observation_valid : observation.Valid (fiber E.Q t)
  /-- The differential has its specified rank at t. -/
  correction_valid : correctionBlock.Valid (fiber E.D t)
  /-- The augmented input block is valid at the point. -/
  inputAug_valid : inputAug.Valid (fiber (augment E.L E.s) t)
  /-- The augmented joint block is valid at the point. -/
  jointAug_valid : jointAug.Valid (fiber (augment E.M E.c) t)
  /-- The decision pivot is valid at the point. -/
  decision_valid : decisionBlock.Valid (fiber E.K t)
  /-- The numerical pivot is valid at the point. -/
  numerical_valid : numericalBlock.Valid (fiber (fromRows E.Q E.B) t)

/-- The ordered selections exist at every point of the base, without a
solvability assumption for any of the systems. -/
theorem exists_pivots [Fintype I] [Fintype P] [Fintype J] : Nonempty (E.Pivots t) := by
  obtain ⟨a, ha⟩ := (rank_eq_iff (fiber E.L t) _).mp rfl
  obtain ⟨b, hb⟩ := (rank_eq_iff (fiber E.M t) _).mp rfl
  obtain ⟨c, hc⟩ := (rank_eq_iff (fiber E.Q t) _).mp rfl
  obtain ⟨d, hd⟩ := (rank_eq_iff (fiber E.D t) _).mp rfl
  obtain ⟨e, he⟩ := (rank_eq_iff (fiber (augment E.L E.s) t) _).mp rfl
  obtain ⟨f, hf⟩ := (rank_eq_iff (fiber (augment E.M E.c) t) _).mp rfl
  obtain ⟨g, hg⟩ := (rank_eq_iff (fiber E.K t) _).mp rfl
  obtain ⟨l, hl⟩ := (rank_eq_iff (fiber (fromRows E.Q E.B) t) _).mp rfl
  exact ⟨⟨a, b, c, d, e, f, g, l, ha, hb, hc, hd, he, hf, hg, hl⟩⟩

namespace Pivots

variable {E t} (p : E.Pivots t)

/-- The intersection of the eight chosen determinantal charts. -/
def conditions : Set R :=
  ((p.input.conditions E.L ∪ p.inputAug.conditions (augment E.L E.s)) ∪
    (p.joint.conditions E.M ∪ p.jointAug.conditions (augment E.M E.c))) ∪
  ((p.decisionBlock.conditions E.K ∪ p.correctionBlock.conditions E.D) ∪
    (p.observation.conditions E.Q ∪ p.numericalBlock.conditions (fromRows E.Q E.B)))

variable [Fintype I] [Fintype P] [Fintype J]

/-- Every chosen determinant or equation is among the finite rank tests. -/
theorem conditions_subset : p.conditions ⊆ E.allTests :=
  Set.union_subset_union
    (Set.union_subset_union
      (Set.union_subset_union (Pivot.conditions_subset p.input_valid)
        (Pivot.conditions_subset p.inputAug_valid))
      (Set.union_subset_union (Pivot.conditions_subset p.joint_valid)
        (Pivot.conditions_subset p.jointAug_valid)))
    (Set.union_subset_union
      (Set.union_subset_union (Pivot.conditions_subset p.decision_valid)
        (Pivot.conditions_subset p.correction_valid))
      (Set.union_subset_union (Pivot.conditions_subset p.observation_valid)
        (Pivot.conditions_subset p.numerical_valid)))

/-- Each field-valued point of the chosen chart has the eight original
ranks, even when unselected minors vary. -/
theorem ranks {k : Type*} [Field k] {f : R →+* k} (h : Realizes p.conditions t f) :
    (E.map f).ranks = (E.atPoint t).ranks := by
  have hm := h.left.right.left.chosen_rank p.joint_valid
  have hc := h.left.right.right.chosen_rank p.jointAug_valid
  have hk := h.right.left.left.chosen_rank p.decision_valid
  have hq := h.right.right.left.chosen_rank p.observation_valid
  have hb := h.right.right.right.chosen_rank p.numerical_valid
  have hs := h.left.left.right.chosen_rank p.inputAug_valid
  simp only [fiber, map_M, map_c, map_K, map_Q, map_augment, fromRows_map] at hm hc hk hq hb hs
  exact RankData.ext (h.left.left.left.chosen_rank p.input_valid) hs hm hc hk
    (h.right.left.right.chosen_rank p.correction_valid) hq hb

end Pivots

end Equations

end SHIGURE.RepairCharts
