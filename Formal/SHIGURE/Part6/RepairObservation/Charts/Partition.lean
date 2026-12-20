import Formal.SHIGURE.Part6.RepairObservation.Charts.Constructible
import Formal.SHIGURE.Part6.RepairObservation.Charts.Kernel

/-! # Simultaneous stratification of the repair equations

## Implementation notes

Theorem 21.12 concerns every scope and query set at once. The types of the
coordinates may depend on both, so we assemble their finitely many scalar
tests, then compare the eight ordinary ranks. This permits comparison even
between residue fields of different points, without identifying their vectors.
-/

noncomputable section

namespace SHIGURE.RepairCharts

open Matrix Topology

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S]
  {X Y : Set R} {t : PrimeSpectrum R} {φ : R →+* S}

/-- Keep the conditions in the first subfamily of a common chart. -/
theorem Realizes.left (h : Realizes (X ∪ Y) t φ) : Realizes X t φ :=
  h.mono Set.subset_union_left

/-- Keep the conditions in the second subfamily of a common chart. -/
theorem Realizes.right (h : Realizes (X ∪ Y) t φ) : Realizes Y t φ :=
  h.mono Set.subset_union_right

/-- The eight ranks occurring in the two consistency tests and (21.11). -/
@[ext]
structure RankData where
  /-- Rank of the known equations. -/
  known : ℕ
  /-- Rank with the specified known value appended. -/
  knownAug : ℕ
  /-- Rank of the simultaneous equations. -/
  joint : ℕ
  /-- Rank with their joint right hand side appended. -/
  jointAug : ℕ
  /-- Rank of K in (21.10). -/
  decision : ℕ
  /-- Rank of the permitted differential. -/
  differential : ℕ
  /-- Rank of Q in (21.10). -/
  observation : ℕ
  /-- Rank after appending the input coefficient B below Q. -/
  numerical : ℕ

namespace Equations

variable {I : Type*} {N : Type*} {P : Type*} {H : Type*} {J : Type*}
variable [Fintype N] [Fintype H] (E : Equations R I N P H J)

/-- The finite tests for one scope and one set of queried names. -/
def allTests : Set R :=
  ((tests E.L ∪ tests (augment E.L E.s)) ∪ (tests E.M ∪ tests (augment E.M E.c))) ∪
  ((tests E.K ∪ tests E.D) ∪ (tests E.Q ∪ tests (fromRows E.Q E.B)))

/-- Only finite row and column sets enter this collection. -/
theorem allTests_finite [Finite I] [Finite P] [Finite J] : E.allTests.Finite :=
  (((tests_finite _).union (tests_finite _)).union
    ((tests_finite _).union (tests_finite _))).union
    (((tests_finite _).union (tests_finite _)).union
      ((tests_finite _).union (tests_finite _)))

variable {k : Type*} [Field k] {k' : Type*} [Field k']

/-- The simultaneous rank data in Theorem 21.12 computed from the given matrices. -/
def ranks (F : Equations k I N P H J) : RankData :=
  ⟨F.L.rank, (augment F.L F.s).rank, F.M.rank, (augment F.M F.c).rank,
    F.K.rank, F.D.rank, F.Q.rank, (fromRows F.Q F.B).rank⟩

/-- Any field specialization of a chart has the same eight ranks as the
residue data used to specify the chart. -/
theorem ranks_map [Fintype I] [Fintype P] [Fintype J] {f : R →+* k}
    (h : Realizes E.allTests t f) : (E.map f).ranks = (E.atPoint t).ranks := by
  have hm := h.left.right.left.rank
  have hc := h.left.right.right.rank
  have hk := h.right.left.left.rank
  have hq := h.right.right.left.rank
  have hb := h.right.right.right.rank
  have hs := h.left.left.right.rank
  simp only [fiber, map_M, map_c, map_K, map_Q, map_augment, fromRows_map] at hm hc hk hq hb hs
  exact RankData.ext h.left.left.left.rank hs hm hc hk h.right.left.right.rank hq hb

variable {F : Equations k I N P H J} {G : Equations k' I N P H J}

/-- The nonemptiness test is constant on a rank part. -/
theorem hasInput_congr (e : F.ranks = G.ranks) :
    (∃ v, F.L *ᵥ v = F.s) ↔ ∃ v, G.L *ᵥ v = G.s := by
  rw [F.hasInput_iff, G.hasInput_iff]
  exact iff_of_eq (congrArg (fun a : RankData => a.known = a.knownAug) e)

/-- Existence of a solvable reference input is constant on a rank part. -/
theorem hasSolution_congr (e : F.ranks = G.ranks) :
    (∃ v h, F.L *ᵥ v = F.s ∧ F.D *ᵥ h = F.b + F.B *ᵥ v) ↔
      ∃ v h, G.L *ᵥ v = G.s ∧ G.D *ᵥ h = G.b + G.B *ᵥ v := by
  rw [F.hasSolution_iff, G.hasSolution_iff]
  exact iff_of_eq (congrArg (fun a : RankData => a.joint = a.jointAug) e)

/-- The decision kernel condition is constant on a rank part. -/
theorem decision_congr (e : F.ranks = G.ranks) :
    (∀ w, F.L *ᵥ w = 0 → F.O *ᵥ w = 0 → ∃ h, F.D *ᵥ h = F.B *ᵥ w) ↔
    (∀ w, G.L *ᵥ w = 0 → G.O *ᵥ w = 0 → ∃ h, G.D *ᵥ h = G.B *ᵥ w) := by
  rw [F.decision_iff, G.decision_iff]
  exact iff_of_eq (congrArg (fun a : RankData => a.decision = a.differential + a.observation) e)

/-- The numerical correction kernel condition is constant on a rank part. -/
theorem numerical_congr (e : F.ranks = G.ranks) :
    (∀ w, F.L *ᵥ w = 0 → F.O *ᵥ w = 0 → F.B *ᵥ w = 0) ↔
    (∀ w, G.L *ᵥ w = 0 → G.O *ᵥ w = 0 → G.B *ᵥ w = 0) := by
  rw [F.numerical_iff, G.numerical_iff]
  exact iff_of_eq (congrArg (fun a : RankData => a.numerical = a.observation) e)

end Equations

variable {ι : Type*} {I : ι → Type*} {N : ι → Type*} {P : ι → Type*}
  {H : ι → Type*} {J : ι → Type*} [∀ i, Fintype (N i)] [∀ i, Fintype (H i)]
  (E : ∀ i, Equations R (I i) (N i) (P i) (H i) (J i))

/-- Take every scope and every query set simultaneously in Theorem 21.12. -/
def jointTests : Set R := ⋃ i, (E i).allTests

/-- The common refinement of all the determinantal tests in (21.10) and (21.11). -/
def partition : Set (Set (PrimeSpectrum R)) := parts (jointTests E)

/-- Every individual matrix family obeys its chart conditions on the common chart. -/
theorem realizes_single (h : Realizes (jointTests E) t φ) (i : ι) :
    Realizes (E i).allTests t φ :=
  h.mono (Set.subset_iUnion (fun j => (E j).allTests) i)

variable [Finite ι] [∀ i, Fintype (I i)] [∀ i, Fintype (P i)] [∀ i, Fintype (J i)]

/-- The simultaneous list consists of finitely many regular functions. -/
theorem jointTests_finite : (jointTests E).Finite :=
  Set.finite_iUnion fun i => (E i).allTests_finite

/-- Theorem 21.12, a single finite constructible partition of Spec R,
locally closed with all eight ranks constant for every scope and query set. -/
theorem partition_spec :
    (partition E).Finite ∧ Setoid.IsPartition (partition E) ∧
      ∀ C ∈ partition E, IsConstructible C ∧ IsLocallyClosed C ∧
        ∀ t ∈ C, ∀ u ∈ C, ∀ i, ((E i).atPoint t).ranks = ((E i).atPoint u).ranks := by
  have hz := jointTests_finite E
  refine ⟨parts_finite _ hz, parts_partition _, ?_⟩
  intro C hc
  refine ⟨parts_constructible _ hz hc, parts_locallyClosed _ hz hc, ?_⟩
  intro t ht u hu i
  exact (E i).ranks_map (realizes_single E (parts_realizes _ hc hu ht) i)

end SHIGURE.RepairCharts
