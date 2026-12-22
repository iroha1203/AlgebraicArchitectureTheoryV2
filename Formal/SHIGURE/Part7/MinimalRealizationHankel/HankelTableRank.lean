import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelRank
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelShifts
import Formal.SHIGURE.Part2.MinimalScheme.GeometryCore

/-!
# The prescribed ranks and minimality of the system reconstructed from a table

The actual short input and output coordinates of Setting 23.7 supply
finite row and column labels. Theorem 23.10 tests the minors of each
unshifted map in these labels. Together with the shift equations this
makes the reconstructed system minimal.

## Implementation notes

All free presentations in the definition of the minor conditions are
for the known input and output sheaves. The state sheaf is the actual
categorical image, which may have no global basis. Its rank and the
epimorphism of the dual observation follow from the local pivot argument.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal SHIGURE.SchemeDescent

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}}
variable {p q n : S → ℕ} {d : ℕ} [Fintype S] [∀ s t, Finite (Op s t)]

namespace HankelTable

/-- Number the named coordinates by a fixed finite set. The numbering
depends only on the labels and is independent of the base scheme. -/
def coordinateFrame (X : Scheme.{u}) (J : Type u) [Finite J] :
    coordinateSheaf X J ≅ freeModule X (Nat.card J) :=
  (SheafOfModules.freeFunctor (R := X.ringCatSheaf)).mapIso
    (((Finite.equivFin J).trans Equiv.ulift.symm).toIso)

/-- Input indices are precisely the bounded word and port labels of Part 2. -/
def inputFrame (X : Scheme.{u}) (Op : S → S → Type u) [∀ s t, Finite (Op s t)]
    (p : S → ℕ) (s : S) (d : ℕ) :
    boundedInputModule X Op p s d ≅
      freeModule X (Nat.card (MinimalRing.InputCoordinate (Op := Op) p s d)) :=
  inputCoordinateSheafIso X Op p s d ≪≫ coordinateFrame X _

/-- Output indices are the short output words with their named coordinates. -/
def outputFrame (X : Scheme.{u}) (Op : S → S → Type u) [∀ s t, Finite (Op s t)]
    (q : S → ℕ) (s : S) (d : ℕ) :
    boundedOutputModule X Op q s d ≅
      freeModule X (Nat.card (MinimalRing.OutputCoordinate (Op := Op) q s d)) := by
  let e : (Σ w : ShortOutputWord Op s d, ULift.{u} (Fin (q w.1.1))) ≃
      MinimalRing.OutputCoordinate (Op := Op) q s d :=
    { toFun := fun a => ⟨a.1, a.2.down⟩
      invFun := fun a => ⟨a.1, ⟨a.2⟩⟩
      left_inv := by intro a; cases a; rfl
      right_inv := by intro a; rfl }
  exact finiteProductFreeIso (X := X) (fun w : ShortOutputWord Op s d => q w.1.1) ≪≫
    (SheafOfModules.freeFunctor (R := X.ringCatSheaf)).mapIso e.toIso ≪≫ coordinateFrame X _

variable (a : HankelTable X Op p q d)

/-- Condition 1 of Theorem 23.10, using only the given table. -/
def Minors (n : S → ℕ) : Prop :=
  ∀ s, HankelChart.MinorCondition (inputFrame X Op p s d)
    (outputFrame X Op q s d) (a.hankelMap s) (n s)

/-- A zero prescribed rank at a sort means exactly that the corresponding
unshifted map must vanish. -/
theorem minorCondition_zero (s : S) :
    HankelChart.MinorCondition (inputFrame X Op p s d) (outputFrame X Op q s d)
      (a.hankelMap s) 0 ↔ a.hankelMap s = 0 :=
  HankelChart.minorCondition_zero_iff _ _ _

/-- Condition 1 can be tested on invertible minor charts. -/
theorem minors_iff_pivots :
    a.Minors n ↔ ∀ s, ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ pvt : RepairCharts.Pivot (Fin (Nat.card (MinimalRing.OutputCoordinate (Op := Op) q s d)))
          (Fin (Nat.card (MinimalRing.InputCoordinate (Op := Op) p s d))) (n s),
        pvt.Valid (framedMatrix (inputFrame X Op p s d)
          (outputFrame X Op q s d) (a.hankelMap s) U.1) :=
  forall_congr' fun _ => HankelChart.minorCondition_iff_pivots _ _ _

/-- The actual image has the required rank and an inclusion whose dual is
epi exactly when the two minor ideals have the prescribed values. -/
theorem minors_iff_image :
    a.Minors n ↔ ∀ s, IsFiniteLocallyFreeOfRank (a.state s) (n s) ∧
      Epi (dualMap (a.inclusion s)) :=
  forall_congr' fun _ => HankelChart.minorCondition_iff_image _ _ _

/-- The reconstruction has the prescribed ranks. -/
theorem reconstruct_ranks (hm : a.Minors n) (h : a.Shifts) :
    HasRanks (a.reconstruct h) n :=
  fun s => ((a.minors_iff_image.mp hm) s).1

/-- Lemma 23.8 applied to the reconstructed system. The two bounded maps
are the canonical epimorphism and the image inclusion. -/
theorem reconstruct_isMinimal (a : HankelTable X Op p q (wordBound n))
    (hm : a.Minors n) (h : a.Shifts) (hpos : 0 < ∑ s, n s) :
    IsMinimal (a.reconstruct h) := by
  apply (isMinimal_iff_bounded _ n (a.reconstruct_ranks hm h) hpos).mpr
  constructor
  · intro s
    change Epi (boundedWordReachMap (a.reconstruct h) s (wordBound n))
    rw [a.reach_reconstruct h]
    infer_instance
  · intro s
    change Epi (dualMap (boundedObservationMap (a.reconstruct h) s (wordBound n)))
    rw [a.observation_reconstruct h]
    exact ((a.minors_iff_image.mp hm) s).2

end HankelTable

/-- Necessity of Condition 1 for every minimal system of the given ranks,
without a choice of a global basis for its states. -/
theorem publicTable_minors (A : LinearSystem X Op p q) (hr : HasRanks A n)
    (hm : IsMinimal A) (hpos : 0 < ∑ s, n s) :
    (publicTable A (wordBound n)).Minors n := by
  intro s
  rw [publicTable_hankelMap]
  have hb := (isMinimal_iff_bounded A n hr hpos).mp hm
  letI : Epi (boundedWordReachMap A s (wordBound n)) := hb.1 s
  letI : Epi (dualMap (boundedObservationMap A s (wordBound n))) := hb.2 s
  exact HankelChart.minorCondition_of_factors _ _ _ _ (hr s)

end

end SHIGURE.MinimalScheme
