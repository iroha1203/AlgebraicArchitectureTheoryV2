import Formal.SHIGURE.Part4.Ariadne.NetworkInputLayout
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Costs
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Hidden
import Formal.SHIGURE.Part6.IntegerAffineRepair.Affine.Instances
import Formal.SHIGURE.Part6.RepairObservation.Effective.Integer

/-! # Tests with an exact reading and a parity reading

## Implementation notes

The two questions have the same row and different answer groups. Use
the actual decoder tests for the generated lattice of Example 21.26.
Adding a unit offset flips the Boolean returned by the residue decoder.
Then change the input to the odd coset of the parity kernel. In the
equation 0h = v this coset illustrates the reason for requiring a
soluble reference point in the necessity direction of (21.15).
For the support condition we reuse the four types of edges in the
finite layout of Example 11.14.
-/

namespace SHIGURE.Correction.Integral.Examples

open Query Query.Decision Effective.Integer Matrix
open scoped NNReal

/-- The generated input family for 2h = v contains a feasible point. -/
theorem feasible : ∃ v ∈ data.F, data.E.Solvable v := by
  obtain ⟨v, _, _, h, _⟩ := no_question_pair
  exact ⟨v, Effective.Integer.direction _, h⟩

/-- On this same family parity determines feasibility. With no questions
at all, the two inputs supplied by the solver have opposite answers. -/
theorem decision_pair :
    Selects (fun v : data.F => rows.observe {false} v.val) (fun v => data.E.Decision v.val) ∧
    ¬ Selects (fun v : data.F => rows.observe ∅ v.val) (fun v => data.E.Decision v.val) := by
  refine ⟨(data.decisionFailure_iff_selects _ _ feasible).mp parity_decision, ?_⟩
  intro h
  obtain ⟨v, u, _, hv, hu⟩ := no_question_pair
  have e : rows.observe ∅ v = rows.observe ∅ (v + u) :=
    (rows.observe_eq_iff _ _ _).mpr fun _ hj => (Finset.notMem_empty _ hj).elim
  obtain ⟨z, hz⟩ := (selects_iff_common _ _).mp h ⟨v, Effective.Integer.direction _⟩
  have yes := (hz ⟨v, Effective.Integer.direction _⟩ rfl).mpr hv
  exact hu ((hz ⟨v + u, Effective.Integer.direction _⟩ e).mp yes)

/-- Exact and parity readings together allow concrete corrections on
the entire image. Removing the exact reading destroys this property. -/
theorem numerical_pair :
    Selects (fun v : data.F => rows.observe Finset.univ v.val) (fun v => data.E.Valid v.val) ∧
    ¬ Selects (fun v : data.F => rows.observe {false} v.val) (fun v => data.E.Valid v.val) :=
  ⟨(data.numericalFailure_iff_selects _ _ feasible).mp exact_numerical,
    fun h => parity_numerical ((data.numericalFailure_iff_selects _ _ feasible).mpr h)⟩

open IntegerAffineRepair.Obstruction

/-- Twice every right hand side lies in the image, so the computed
free projection is zero independently of the chosen Smith basis. -/
theorem twice_free (t : Fin 1 → ℤ) : free data.D t = 0 := by
  have im := (Effective.Integer.image (t + t)).mpr ⟨t 0, (two_mul _).symm⟩
  change ∃ h, data.D *ᵥ h = (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ (t + t) at im
  rw [one_mulVec] at im
  have e := ((omega_zero_iff_parts _ _).mp ((omega_eq_zero_iff _ _).mpr im)).2
  rw [map_add] at e
  funext i
  have h := congrFun e i
  rw [Pi.add_apply, Pi.zero_apply] at h
  rw [Pi.zero_apply]
  omega

/-- With the same matrices, change the equation to 2h = 1 + v. -/
abbrev offset : Data 1 1 1 := {data.integral with b := fun _ => 1}

/-- The generated questions and their decoder, including the offset,
now accept exactly the odd integers. -/
theorem compiled_iff (v : Fin 1 → ℤ) :
    offset.residueAnswer (offset.residueRows.observe Finset.univ v) = true ↔
      2 ∣ 1 + v 0 := by
  have h := offset.residueAnswer_valid (twice_free _) (fun _ _ => twice_free _)
    ⟨v, Effective.Integer.direction _⟩
  refine h.trans ((offset.solvable_iff v).trans ?_)
  have im := Effective.Integer.image ((fun _ => 1) + v)
  change (∃ a, data.D *ᵥ a = (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ ((fun _ => 1) + v)) ↔ _ at im
  change (∃ a, data.D *ᵥ a = (fun _ => 1) + (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ v) ↔ _
  rw [one_mulVec] at im ⊢
  exact im

/-- The compiled decoder succeeds at one and fails at zero. -/
theorem compiled_pair :
    offset.residueAnswer (offset.residueRows.observe Finset.univ (fun _ => 1)) = true ∧
    offset.residueAnswer (offset.residueRows.observe Finset.univ 0) ≠ true :=
  ⟨(compiled_iff _).mpr (by decide), mt (compiled_iff _).mp (by decide)⟩

/-- The input starts at one and may move by any even integer. -/
abbrev odd : Data 1 1 1 := ⟨0, 1, 0, fun _ => 1, (rows.ask false).ker⟩

/-- The zero matrix cannot produce any member of the odd translate. -/
theorem odd_impossible (x : odd.F) : ¬ odd.E.Solvable x.val := by
  rw [odd.solvable_iff]
  rintro ⟨a, h⟩
  change (0 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ a = 0 + (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ x.val at h
  rw [zero_mulVec, one_mulVec, zero_add] at h
  have ht := (rows.ask_zero_iff false (x.val - odd.v₀)).mp x.property
  rw [observed, ← h, Pi.sub_apply, Pi.zero_apply] at ht
  exact (by decide : ¬ (2 : ℤ) ∣ 0 - 1) ht

/-- The actual translate contains one and omits the soluble input zero. -/
theorem odd_inputs : (fun _ => 1) ∈ odd.F ∧ (0 : Fin 1 → ℤ) ∉ odd.F := by
  refine ⟨odd.origin_mem, fun hv => odd_impossible ⟨0, hv⟩ ?_⟩
  rw [odd.solvable_iff]
  exact ⟨0, by simp⟩

/-- Both kernel containments fail with no observations in this example.
The displacement two is nonzero and absent from the correction image. -/
theorem odd_kernel_failure :
    ¬ odd.N.map odd.B.mulVecLin.toAddMonoidHom ≤ odd.D.mulVecLin.toAddMonoidHom.range ∧
    ¬ odd.N ≤ odd.B.mulVecLin.toAddMonoidHom.ker := by
  let t : Fin 1 → ℤ := fun _ => 2
  have ht : t ∈ odd.N := by
    apply (rows.ask_zero_iff false t).mpr
    rw [observed]
    exact dvd_refl _
  have ne : t ≠ 0 := fun h => (by decide : (2 : ℤ) ≠ 0) (congrFun h 0)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h (show odd.B.mulVecLin t ∈ odd.N.map odd.B.mulVecLin.toAddMonoidHom
      from ⟨t, ht, rfl⟩)
    change (0 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ a = (1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ t at ha
    rw [zero_mulVec, one_mulVec] at ha
    exact ne ha.symm
  · intro h
    exact ne ((one_mulVec t).symm.trans (h ht))

/-- Even though neither containment holds, the two zero-query procedures
are optimal at every nonnegative price on the same odd coset. -/
theorem odd_costs (c : Bool → ℝ≥0) :
    adaptiveCost (fun j (v : odd.F) => rows.ask j v.val) (fun v => odd.E.Decision v.val) c = 0 ∧
    adaptiveCost (fun j (v : odd.F) => rows.ask j v.val) (fun v => odd.E.Valid v.val) c = 0 :=
  ⟨(odd.impossible_costs rows.ask c odd_impossible).2.1,
    (odd.impossible_costs rows.ask c odd_impossible).2.2.2⟩

open Ariadne Ariadne.Network

/-- Admitting only the candidate b keeps the always allowed edge e and
excludes both the unselected c and the fixed input edge rx. -/
theorem permitted_pair :
    Network.b.val ∈ permitted design {Network.b} ∧ loop .e ∈ permitted design {Network.b} ∧
    c.val ∉ permitted design {Network.b} ∧ loop .rx ∉ permitted design {Network.b} := by
  refine ⟨.inr ⟨Network.b, rfl, rfl⟩, .inl ((always _).mpr (.inl rfl)), ?_, ?_⟩
  · rintro (ha | ⟨i, hi, he⟩)
    · exact design.disjoint c ha
    · have h : i = Network.b := hi
      subst i
      exact distinct (Subtype.ext he)
  · have hf : loop .rx ∈ design.P.edges := .inl rfl
    rintro (ha | ⟨i, _, he⟩)
    · exact ha.1 hf
    · exact design.outside i.val i.property (he.symm ▸ hf)

end SHIGURE.Correction.Integral.Examples
