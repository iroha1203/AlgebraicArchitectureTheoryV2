import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientGeneration
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientGluing
import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveQuotientMembership

/-! # Descent of bounded projective substitutions

## Implementation notes

The intrinsic coordinate of a substitution lies in the image of the
degree filtration exactly when this holds in each free chart. The local
representatives themselves impose no descent data. A separate application
to the symmetric algebra, before taking the quotient, treats the actual
polynomial of a designated ambient operation.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation.Cover

open SymmetricAlgebra

noncomputable section

variable {R : Type u} [CommRing R] {P Q : Presentation R} (C : Cover P Q)

/-- Classes in the global quotient admit a bounded representative exactly
when all the restricted classes do, even with unrelated choices of lifts. -/
theorem classes_iff (x : P.Coord) (d : ℕ) :
    x ∈ P.classes d ↔ ∀ i : C.opens,
      P.mapCoord (Localization.Away i.val) x ∈
        (P.change (Localization.Away i.val)).classes d := by
  constructor
  · rintro ⟨p, hp, rfl⟩ i
    exact ⟨_, Presentation.extend_bounded _ hp, (P.mapCoord_classOf _ p).symm⟩
  · intro h
    apply mem_of_chart_span C.opens C.spans (P.classes d) x
      (fun i => (P.change (Localization.Away i.val)).Coord)
      (fun i => (P.tensorEquiv (Localization.Away i.val)).toLinearEquiv)
      (fun i => P.mapCoord (Localization.Away i.val))
      (fun i => P.tensorEquiv_one_tmul _)
    intro i
    rw [← P.classes_eq_span _ (C.input i)]
    exact h i

/-- The full symmetric algebra detects degree locally before any equation
ideal is imposed. -/
theorem bounded_iff (x : Sym R P.ambient) (d : ℕ) :
    x ∈ P.bounded d ↔ ∀ i : C.opens,
      P.extendSym (Localization.Away i.val) x ∈
        (P.change (Localization.Away i.val)).bounded d := by
  refine ⟨fun hx _ => Presentation.extend_bounded _ hx, fun h => ?_⟩
  apply mem_of_chart_span C.opens C.spans (P.bounded d) x
    (fun i => Sym (Localization.Away i.val) (P.extension (Localization.Away i.val)))
    (fun i => (P.symEquiv (Localization.Away i.val)).toLinearEquiv)
    (fun i => P.extendSym (Localization.Away i.val))
    (fun i => P.symEquiv_one_tmul _)
  intro i
  rw [← P.bounded_eq_span _ (C.input i)]
  exact h i

/-- The degree condition on a graph of solutions is detected on any one
simultaneous free cover of the two presentations. -/
theorem hasBound_iff (G : Graph P Q) (d : ℕ) :
    G.HasBound d ↔ ∀ i : C.opens, (C.read G i).HasBound d := by
  refine ⟨fun h i => Frame.local_bound _ h (C.input i) (C.output i), fun h l => ?_⟩
  apply (C.classes_iff _ d).mpr
  intro i
  rw [← Graph.pull_change_mapCoord, Presentation.mapCoord_coord]
  exact ((C.input i).hasBound_iff (C.output i) (G.change (Localization.Away i.val)) d).mp
    (h i) (Q.extendForm _ l)

/-- Descent of the actual ambient bound uses the polynomials of the
retained operations on the whole free modules in the charts. -/
theorem retained_bound_iff (F : Ambient P Q) (d : ℕ) :
    F.HasBound d ↔ ∀ (i : C.opens) j,
      (((C.input i).retained (C.output i)
        (F.change (Localization.Away i.val))).operation.polynomial j).totalDegree ≤ d := by
  refine ⟨fun h i => Frame.local_retained _ h (C.input i) (C.output i), fun h l => ?_⟩
  apply (C.bounded_iff _ d).mpr
  intro i
  let S := Localization.Away i.val
  have hi := ((C.input i).retained_bound_iff (C.output i) (F.change S) d).mp (h i)
  have hh := hi (Q.extendForm S l)
  have hc : ι S (Module.Dual S (Q.change S).ambient) (Q.extendForm S l) =
      Q.extendSym S (ι R _ l) := (Q.extendSym_ι S l).symm
  rw [F.change_operation S, hc, extendAmbient_apply] at hh
  exact hh

/-- Gluing at fixed degree. The compatibility condition is just agreement
of the quotient maps, including when neither module has a global basis. -/
def boundedEquiv (d : ℕ) :
    {G : Graph P Q // G.HasBound d} ≃
      {L : {L : C.Family // C.Compatible L} // ∀ i, (L.val i).HasBound d} :=
  Equiv.subtypeEquiv C.equiv (fun G => C.hasBound_iff G d)

/-- Each input family is recovered on every chart as an equality of all
of the original graph tables, with the chosen degree still in force. -/
theorem read_bounded_symm (d : ℕ)
    (L : {L : {L : C.Family // C.Compatible L} // ∀ i, (L.val i).HasBound d}) :
    C.read ((C.boundedEquiv d).symm L).val = L.val.val :=
  congrArg (fun K => K.val.val) ((C.boundedEquiv d).apply_symm_apply L)

end

end SHIGURE.Reconstruction.ProjectiveEquation.Cover
