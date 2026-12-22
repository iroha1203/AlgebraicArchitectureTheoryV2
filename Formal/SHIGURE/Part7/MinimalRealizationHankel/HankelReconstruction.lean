import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTableRank
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelUniqueness

/-!
# Existence and reconstruction for a prescribed public table

Theorem 23.10 gives three necessary and sufficient tests before any
minimal realization is supplied. The first two tests produce an actual
system on image sheaves. The third tests the original written Laws,
including expressions of arbitrarily large finite length.

## Implementation notes

The bounded word comparison of Theorem 23.9 first identifies the two
underlying systems without using any Law. Transport across that
isomorphism proves necessity of the Law test. The pullback comparison
uses actual theorem-level uniqueness on the new test scheme.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X Y : Scheme.{u}}
variable {p q n : S → ℕ} {k : Type u} [CommRing k]
variable {P : LinearLawPresentation k Op} {b : X ⟶ Spec (CommRingCat.of k)}
variable [Fintype S] [∀ s t, Finite (Op s t)]

namespace HankelTable

/-- The three conditions of Theorem 23.10. The first two are tests on the
proposed entries alone. The last is evaluated on the induced maps of the
actual images and contains no additional realization data. -/
structure Valid (a : HankelTable X Op p q (wordBound n)) (P : LinearLawPresentation k Op)
    (b : X ⟶ Spec (CommRingCat.of k)) : Prop where
  /-- The prescribed upper and lower minor ideals at each sort. -/
  minors : a.Minors n
  /-- The shifted maps kill the source kernels and land in the target images. -/
  shifts : a.Shifts
  /-- The unique induced operations, inputs and observations satisfy every Law. -/
  laws : SatisfiesLinearLaws P b (a.reconstruct shifts)

variable (a : HankelTable X Op p q (wordBound n))

/-- The actual realization supplied by the tests on the table. -/
def realize (hpos : 0 < ∑ s, n s) (h : a.Valid (n := n) P b) :
    MinimalRealization P p q n b :=
  ⟨a.reconstruct h.shifts, a.reconstruct_ranks h.minors h.shifts, h.laws,
    a.reconstruct_isMinimal h.minors h.shifts hpos⟩

/-- The realization returns precisely the given entries. -/
theorem publicTable_realize (hpos : 0 < ∑ s, n s) (h : a.Valid (n := n) P b) :
    publicTable (a.realize hpos h).obj (wordBound n) = a :=
  a.publicTable_reconstruct h.shifts

end HankelTable

/-- The reach and observation maps of a minimal system witness both shift
conditions, using the monomorphism of Lemma 23.8. -/
theorem publicTable_shifts (A : LinearSystem X Op p q) (hr : HasRanks A n)
    (hm : IsMinimal A) (hpos : 0 < ∑ s, n s) :
    (publicTable A (wordBound n)).Shifts := by
  apply HankelTable.shifts_of_factorization _
    (fun s => boundedWordReachMap A s (wordBound n))
    (fun s => boundedObservationMap A s (wordBound n))
    (fun e => A.operation e)
  · exact ((isMinimal_iff_bounded A n hr hpos).mp hm).1
  · exact IsMinimal.observation_mono hr hpos hm
  · exact fun s => (publicTable_hankelMap A s (wordBound n)).symm
  · exact fun e => (publicTable_shiftedHankelMap A e (wordBound n)).symm

/-- Necessary tests for an existing minimal realization. The Law proof uses
the image comparison before specializing to a Law presentation. -/
theorem publicTable_valid (C : MinimalRealization P p q n b) (hpos : 0 < ∑ s, n s) :
    (publicTable C.obj (wordBound n)).Valid (n := n) P b := by
  let a := publicTable C.obj (wordBound n)
  have hm : a.Minors n := publicTable_minors C.obj C.property.1 C.property.2.2 hpos
  have hs : a.Shifts := publicTable_shifts C.obj C.property.1 C.property.2.2 hpos
  let e := systemIsoOfTable (a.reconstruct_ranks hm hs) C.property.1
    (a.reconstruct_isMinimal hm hs hpos) C.property.2.2 hpos (a.publicTable_reconstruct hs)
  exact ⟨hm, hs, LinearSystem.satisfiesLinearLaws_of_iso P b e.symm C.property.2.1⟩

namespace HankelTable

variable (a : HankelTable X Op p q (wordBound n)) (hpos : 0 < ∑ s, n s)

/-- Theorem 23.10. A table arises from a minimal realization exactly when
the two minor ideals, the two shift tests, and every written Law hold. -/
theorem valid_iff_exists (hpos : 0 < ∑ s, n s) :
    a.Valid (n := n) P b ↔
      ∃ C : MinimalRealization P p q n b, publicTable C.obj (wordBound n) = a := by
  constructor
  · exact fun h => ⟨a.realize hpos h, a.publicTable_realize hpos h⟩
  · rintro ⟨C, rfl⟩
    exact publicTable_valid C hpos

/-- Any realization of this particular table is uniquely isomorphic to
the actual construction on its image sheaves. -/
def comparison (h : a.Valid (n := n) P b) (C : MinimalRealization P p q n b)
    (hC : publicTable C.obj (wordBound n) = a) : a.realize hpos h ≅ C :=
  minimalIsoOfTable _ _ hpos ((a.publicTable_realize hpos h).trans hC.symm)

/-- The uniqueness conclusion of Theorem 23.10 for arbitrary sheaves and
their actual structure-preserving maps. -/
theorem comparison_unique (h : a.Valid (n := n) P b) (C : MinimalRealization P p q n b)
    (hC : publicTable C.obj (wordBound n) = a) (φ : a.realize hpos h ≅ C) :
    φ = a.comparison hpos h C hC :=
  minimal_iso_unique _ _ _ _

/-- Every arbitrary test-scheme pullback preserves all three conditions,
even for nonflat coefficient changes. -/
theorem Valid.pullback {a : HankelTable X Op p q (wordBound n)}
    (h : a.Valid (n := n) P b) (hpos : 0 < ∑ s, n s) (f : Y ⟶ X) :
    (a.pullback f).Valid (n := n) P (f ≫ b) := by
  apply ((a.pullback f).valid_iff_exists hpos).mpr
  refine ⟨(minimalRealizationPullback P p q n f).obj (a.realize hpos h), ?_⟩
  change publicTable (pullbackSystem f (a.realize hpos h).obj) (wordBound n) = a.pullback f
  rw [publicTable_pullback, a.publicTable_realize]

/-- Reconstructing after pullback canonically gives the pullback of the
reconstructed system, including every induced operation. -/
def realizePullbackIso (h : a.Valid (n := n) P b) (f : Y ⟶ X) :
    (a.pullback f).realize hpos (h.pullback hpos f) ≅
      (minimalRealizationPullback P p q n f).obj (a.realize hpos h) := by
  apply (a.pullback f).comparison hpos (h.pullback hpos f)
  change publicTable (pullbackSystem f (a.realize hpos h).obj) (wordBound n) = a.pullback f
  rw [publicTable_pullback, a.publicTable_realize]

/-- Naturality of the comparison with any realization under coefficient
change. The two routes give the same actual isomorphism. -/
theorem comparison_pullback (h : a.Valid (n := n) P b) (C : MinimalRealization P p q n b)
    (hC : publicTable C.obj (wordBound n) = a) (f : Y ⟶ X) :
    a.realizePullbackIso hpos h f ≪≫
        (minimalRealizationPullback P p q n f).mapIso (a.comparison hpos h C hC) =
      (a.pullback f).comparison hpos (h.pullback hpos f)
        ((minimalRealizationPullback P p q n f).obj C) (by
          change publicTable (pullbackSystem f C.obj) (wordBound n) = a.pullback f
          rw [publicTable_pullback, hC]) :=
  minimal_iso_unique _ _ _ _

end HankelTable

end

end SHIGURE.MinimalScheme
