import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelShiftCharts
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelTableRank

/-!
# Joint minor charts for a proposed Hankel table

The finite number of sorts allows simultaneous pivot choices on a
neighbourhood of each point. On these charts Conditions 1 and 2 of
Theorem 23.10 amount to the pivot equations and two shift equations.

## Implementation notes

Chart labels are independent of the point and of the scheme. The
fixed port presentations label the input and output word modules.
A chart gives one chosen list of rows and columns at every sort.
-/

namespace SHIGURE.MinimalScheme.HankelTable

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SHIGURE.Minimal SHIGURE.RepairCharts

noncomputable section

universe u

variable {S : Type u} {Op : S → S → Type u} {X : Scheme.{u}}
variable {p q n : S → ℕ} {d : ℕ}

/-- Number of bounded input-word coordinates. -/
abbrev inputs (Op : S → S → Type u) (p : S → ℕ) (s : S) (d : ℕ) :=
  Nat.card (MinimalRing.InputCoordinate (Op := Op) p s d)

/-- Number of bounded observation coordinates. -/
abbrev outputs (Op : S → S → Type u) (q : S → ℕ) (s : S) (d : ℕ) :=
  Nat.card (MinimalRing.OutputCoordinate (Op := Op) q s d)

/-- A pivot at every sort. -/
abbrev Pivots (Op : S → S → Type u) (p q n : S → ℕ) (d : ℕ) :=
  ∀ s, Pivot (Fin (outputs Op q s d)) (Fin (inputs Op p s d)) (n s)

variable [Fintype S] [∀ s t, Finite (Op s t)] (a : HankelTable X Op p q d)

/-- The unshifted matrix in the fixed input and output coordinates. -/
def matrix (U : X.Opens) (s : S) :
    Matrix (Fin (outputs Op q s d)) (Fin (inputs Op p s d)) Γ(X, U) :=
  framedMatrix (inputFrame X Op p s d) (outputFrame X Op q s d) (a.hankelMap s) U

/-- The shifted matrix for one named operation in the same coordinates. -/
def shiftedMatrix (U : X.Opens) {s t : S} (e : Op s t) :
    Matrix (Fin (outputs Op q t d)) (Fin (inputs Op p s d)) Γ(X, U) :=
  framedMatrix (inputFrame X Op p s d) (outputFrame X Op q t d) (a.shiftedHankelMap e) U

/-- The upper minors vanish and the chosen minors are invertible on this open. -/
def Chart (U : X.affineOpens) (c : Pivots Op p q n d) : Prop :=
  ∀ s, (c s).Valid (a.matrix U.1 s)

/-- The two shift equations for every operation on the same joint chart. -/
def ShiftTests (U : X.affineOpens) (c : Pivots Op p q n d) : Prop :=
  ∀ {s t} (e : Op s t), HankelChart.ShiftEquations (c s) (c t)
    (a.matrix U.1 s) (a.matrix U.1 t) (a.shiftedMatrix U.1 e)

/-- The minor conditions hold exactly when the joint charts cover the scheme.
Finiteness of the sorts permits the common refinement. -/
theorem minors_iff_charts :
    a.Minors n ↔ ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ c : Pivots Op p q n d,
      a.Chart U c := by
  rw [a.minors_iff_pivots]
  constructor
  · intro h x
    choose V hv c hc using fun s => h s x
    have hx : x ∈ ⋂ s, ((V s).1 : Set X) := Set.mem_iInter.mpr hv
    obtain ⟨_, ⟨U, hu, rfl⟩, hxU, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx
        (isOpen_iInter_of_finite fun s => (V s).1.isOpen)
    refine ⟨⟨U, hu⟩, hxU, c, fun s => ?_⟩
    have hs : U ≤ (V s).1 := fun _ hy => Set.mem_iInter.mp (hle hy) s
    unfold matrix
    rw [← framedMatrix_restrict _ _ _ hs]
    exact (hc s).map _
  · intro h s x
    obtain ⟨U, hx, c, hc⟩ := h x
    exact ⟨U, hx, c s, hc s⟩

/-- The operation induced on the images satisfies both matrix tests on
every choice of a joint chart. -/
theorem shiftTests_of_shifts (hm : a.Minors n) (h : a.Shifts) (U : X.affineOpens)
    {c : Pivots Op p q n d} (hc : a.Chart U c) : a.ShiftTests U c := by
  intro s t e
  exact HankelChart.shiftEquations_of_operation _ _ _ _ (a.hankelMap s) (a.hankelMap t)
    (a.shiftedHankelMap e) (hm s) (hm t) (h.operation e) (h.operation_fac e) U (hc s) (hc t)

/-- The first two conditions of Theorem 23.10 together are equations and an
invertibility test on a covering family of explicit joint charts. -/
theorem minors_shifts_iff_charts :
    a.Minors n ∧ a.Shifts ↔ ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      ∃ c : Pivots Op p q n d, a.Chart U c ∧ a.ShiftTests U c := by
  constructor
  · rintro ⟨hm, hs⟩ x
    obtain ⟨U, hx, c, hc⟩ := a.minors_iff_charts.mp hm x
    exact ⟨U, hx, c, hc, a.shiftTests_of_shifts hm hs U hc⟩
  · intro h
    have hm : a.Minors n := by
      apply a.minors_iff_charts.mpr
      intro x
      obtain ⟨U, hx, c, hc, _⟩ := h x
      exact ⟨U, hx, c, hc⟩
    have both {s t : S} (e : Op s t) :=
      HankelChart.kernel_image_of_shiftEquations (r := n s) (r' := n t)
        (inputFrame X Op p s d) (outputFrame X Op q s d)
        (inputFrame X Op p t d) (outputFrame X Op q t d)
        (a.hankelMap s) (a.hankelMap t) (a.shiftedHankelMap e) (fun x => by
          obtain ⟨U, hx, c, hc, ht⟩ := h x
          exact ⟨U, hx, c s, c t, hc s, hc t, ht e⟩)
    exact ⟨hm, fun e => (both e).1, fun e => (both e).2⟩

end

end SHIGURE.MinimalScheme.HankelTable
