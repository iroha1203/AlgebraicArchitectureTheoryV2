import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelLawEquations
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelLawSamples
import Formal.SHIGURE.Part7.MinimalRealizationHankel.HankelRankExamples

/-!
# Testing reconstruction on the same minor chart

Theorem 23.10 distinguishes three tests. Changing only the shifted entry
can falsify the second on a chart for the same unshifted matrix. Changing
only the written Law can falsify the third for a fixed public table.

## Implementation notes

We obtain the witnessing affine opens from the covering criteria. This
avoids having to select a numbering of the finite words. Both alternatives
in each test use the same actual local coordinates.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory
open SHIGURE.Minimal HankelTable

noncomputable section

namespace DiagonalHankel

open RankOneHankel

/-- Prescribing rank zero fails the minor test at the only sort and fails
the test on some affine open even with the empty pivot. -/
theorem wrong_rank_chart (R : CommRingCat.{0}) [Nontrivial R] :
    let X := Spec R
    let a := table X 0 0
    ¬ HankelChart.MinorCondition (inputFrame X Loop (fun _ => 2) () 0)
      (outputFrame X Loop (fun _ => 2) () 0) (a.hankelMap ()) 0 ∧
    ∃ U : X.affineOpens, ∃ c : Pivots Loop (fun _ => 2) (fun _ => 2) (fun _ => 0) 0,
      ¬ a.Chart U c := by
  let X := Spec R
  let a := table X 0 0
  constructor
  · intro h
    apply wrong_rank R
    rintro ⟨⟩
    exact h
  · by_contra bad
    apply wrong_rank R
    apply a.minors_iff_charts.mpr
    intro x
    obtain ⟨U, hx, _⟩ := a.minors_iff_charts.mp (table_minors X 0 0) x
    let c : Pivots Loop (fun _ => 2) (fun _ => 2) (fun _ => 0) 0 :=
      fun _ => ⟨Fin.elim0, Fin.elim0⟩
    exact ⟨U, hx, c, Classical.byContradiction fun h => bad ⟨U, c, h⟩⟩

/-- A rank-one minor chart on which the two alternative shifts pass and
fail, respectively. Both use the same two axes and the same pivot. -/
theorem distinct_shifts_chart (R : CommRingCat.{0}) [Nontrivial R] :
    let X := Spec R
    let a := table X 0 0
    let b := table X 0 1
    ∃ U : X.affineOpens, ∃ c : Pivots Loop (fun _ => 2) (fun _ => 2) (fun _ => 1) 0,
      a.Chart U c ∧ b.Chart U c ∧ a.ShiftTests U c ∧ ¬ b.ShiftTests U c := by
  let X := Spec R
  let a := table X 0 0
  let b := table X 0 1
  by_contra bad
  apply complementary_not_shifts R
  suffices both : b.Minors (fun _ => 1) ∧ b.Shifts from both.2
  apply b.minors_shifts_iff_charts.mpr
  intro x
  obtain ⟨U, hx, c, hc⟩ := b.minors_iff_charts.mp (table_minors X 0 1) x
  have ha : a.Chart U c := by
    intro s
    have eq : a.hankelMap s = b.hankelMap s :=
      (unshifted X s 0 0).trans (unshifted X s 0 1).symm
    have he : a.matrix U.1 s = b.matrix U.1 s :=
      congrArg (fun g => framedMatrix (inputFrame X Loop (fun _ => 2) s 0)
        (outputFrame X Loop (fun _ => 2) s 0) g U.1) eq
    rw [he]
    exact hc s
  have hs : a.ShiftTests U c :=
    a.shiftTests_of_shifts (table_minors X 0 0) (same_shifts X 0) U ha
  refine ⟨U, hx, c, hc, ?_⟩
  by_contra hn
  exact bad ⟨U, c, ha, hc, hs, hn⟩

/-- The matrix equations themselves distinguish the two shifted values
of the unique operation. -/
theorem distinct_shift_equations (R : CommRingCat.{0}) [Nontrivial R] :
    let X := Spec R
    let a := table X 0 0
    let b := table X 0 1
    ∃ U : X.affineOpens, ∃ c : Pivots Loop (fun _ => 2) (fun _ => 2) (fun _ => 1) 0,
      a.Chart U c ∧ b.Chart U c ∧
      HankelChart.ShiftEquations (c ()) (c ()) (a.matrix U.1 ()) (a.matrix U.1 ())
        (a.shiftedMatrix U.1 (s := ()) (t := ()) ()) ∧
      ¬ HankelChart.ShiftEquations (c ()) (c ()) (b.matrix U.1 ()) (b.matrix U.1 ())
        (b.shiftedMatrix U.1 (s := ()) (t := ()) ()) := by
  obtain ⟨U, c, ha, hb, hs, ht⟩ := distinct_shifts_chart R
  refine ⟨U, c, ha, hb, hs (s := ()) (t := ()) (), ?_⟩
  intro he
  apply ht
  rintro ⟨⟩ ⟨⟩ ⟨⟩
  exact he

end DiagonalHankel

namespace RankOneHankel

open Examples

/-- The actual minimal rank-one projector passes reconstruction for its
own Law and fails it for the zero Law, at the length prescribed by the ranks. -/
theorem distinct_validity :
    let n : Unit → ℕ := fun _ => 1
    let a := publicTable fixed.obj (wordBound n)
    a.Valid (n := n) projector (𝟙 integerScheme) ∧
      ¬ a.Valid (n := n) (zeroLoopLaw ℤ) (𝟙 integerScheme) := by
  have hp : 0 < ∑ _ : Unit, (1 : ℕ) := by simp
  refine ⟨publicTable_valid fixed hp, ?_⟩
  intro h
  obtain ⟨C, he⟩ := (HankelTable.valid_iff_exists _ hp).mp h
  let e := systemIsoOfTable C.property.1 fixed.property.1 C.property.2.2 fixed.property.2.2 hp he
  have hz := LinearSystem.satisfiesLinearLaws_of_iso _ _ e C.property.2.1
  exact integer_identity_ne_zero
    ((satisfiesLinearLaws_iff_sheaf (zeroLoopLaw ℤ) (𝟙 integerScheme) fixed.obj).mp hz ())

/-- The short columns of this one fixed Hankel image detect the difference
between a two-letter idempotence Law and the one-letter zero Law. -/
theorem distinct_residuals :
    let n : Unit → ℕ := fun _ => 1
    let a := publicTable fixed.obj (wordBound n)
    ∃ hs : a.Shifts, (∀ j, a.residual hs projector (𝟙 integerScheme) j = 0) ∧
      ∃ j, a.residual hs (zeroLoopLaw ℤ) (𝟙 integerScheme) j ≠ 0 := by
  let n : Unit → ℕ := fun _ => 1
  let a := publicTable fixed.obj (wordBound n)
  obtain ⟨yes,no⟩ := distinct_validity
  obtain ⟨hm,hs,he⟩ := (a.valid_iff_residuals projector (𝟙 integerScheme) (n := n)).mp yes
  refine ⟨hs,he,?_⟩
  by_contra! hz
  exact no ((a.valid_iff_residuals (zeroLoopLaw ℤ) (𝟙 integerScheme) (n := n)).mpr ⟨hm,hs,hz⟩)

/-- A chart for the same proposed entries accepts idempotence and rejects
the zero Law, both in the Law matrices and in the full test. -/
theorem distinct_laws_chart :
    let n : Unit → ℕ := fun _ => 1
    let a := publicTable fixed.obj (wordBound n)
    ∃ U : integerScheme.affineOpens, ∃ c : Pivots Loop n n n (wordBound n),
      a.LawTests U c projector (𝟙 integerScheme) ∧
      ¬ a.LawTests U c (zeroLoopLaw ℤ) (𝟙 integerScheme) ∧
      a.ChartTests U c projector (𝟙 integerScheme) ∧
      ¬ a.ChartTests U c (zeroLoopLaw ℤ) (𝟙 integerScheme) := by
  let n : Unit → ℕ := fun _ => 1
  let a := publicTable fixed.obj (wordBound n)
  obtain ⟨yes, no⟩ := distinct_validity
  by_contra bad
  apply no
  apply (a.valid_iff_charts (n := n)).mpr
  intro x
  obtain ⟨U, hx, c, hc⟩ := (a.valid_iff_charts (n := n)).mp yes x
  refine ⟨U, hx, c, hc.1, hc.2.1, ?_⟩
  by_contra hn
  exact bad ⟨U, c, hc.2.2, hn, hc, fun h => hn h.2.2⟩

end RankOneHankel

end

end SHIGURE.MinimalScheme
