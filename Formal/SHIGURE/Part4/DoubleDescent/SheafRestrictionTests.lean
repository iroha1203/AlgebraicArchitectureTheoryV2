import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionData

/-! # Declaration restriction on all common lifts of relative sheaves

## Implementation notes

The test and its lifts depend on the cover alone. Reading a selected
sort therefore uses the very same sections and the same comparison
between the two lifts. This avoids testing just the geometric points.
-/

noncomputable section
namespace SHIGURE.SheafCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Copying Opposite
universe u v
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S) {σ τ : Signature.{u}}
  (n : SignatureNames σ τ) (A : Raw C τ)

/-- The actual section transition is unchanged on the corresponding sort. -/
theorem reduct_apply (s : σ.SortType) {i j : C.I₀} {T : Over S}
    (a : CoverLift C i T) (b : CoverLift C j T)
    (x : ((A.obj i).carrier (n.onSort s)).val.obj (op a.test)) :
    ((charts ((reduct C n).move A)).carrierCharts s).transitionAt a b x =
      ((charts A).carrierCharts (n.onSort s)).transitionAt a b x := rfl

/-- The equations on all common tests agree on the selected sorts. -/
theorem reduct_iff : valid C σ ((reduct C n).move A) ↔
    ∀ s, ((charts A).carrierCharts (n.onSort s)).Coherent := by
  constructor
  · intro h s
    exact ⟨(h s).unit, (h s).cocycle⟩
  · intro h s
    exact ⟨(h s).unit, (h s).cocycle⟩

/-- Restricting any coefficient descent datum preserves all its equations. -/
theorem reduct_valid (h : valid C τ A) : valid C σ ((reduct C n).move A) :=
  (reduct_iff C n A).mpr fun s => h (n.onSort s)

/-- A family of reducts seeing every sort detects both equations. -/
theorem reduct_detect {I : Type v} {ρ : I → Signature.{u}} (m : ∀ i, SignatureNames (ρ i) τ)
    (covers : ∀ s, ∃ i t, (m i).onSort t = s) :
    valid C τ A ↔ ∀ i, valid C (ρ i) ((reduct C (m i)).move A) := by
  refine ⟨fun h i => reduct_valid C _ A h, fun h s => ?_⟩
  obtain ⟨i, t, rfl⟩ := covers s
  exact (reduct_iff C _ A).mp (h i) t

end SHIGURE.SheafCover.Nerve
