import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawTangent

/-! # The loss of presentation equivalence in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open FirstOrder FirstOrder.Axes Jet
open scoped Polynomial
variable (k : Type u) [Field k]

/-- There is no way to reconstruct even the marked deformation fiber
of the old origin while retaining the specified comparison. -/
theorem no_recovery : ¬ Function.Surjective (compare k) := by
  intro s
  obtain ⟨g,h⟩ := s (deformations k 0 ⟨![0,1], (vertical k).1⟩)
  exact lost k ⟨g.val,congrArg Subtype.val h⟩

/-- An equivalence of marked deformations cannot implement the given map. -/
theorem not_equivalent :
    ¬ ∃ e : Line k ≃ Deformations ![0,0] (equations k) (on_axis k 0),
      ∀ g, e g = compare k g := by
  rintro ⟨e,h⟩
  exact no_recovery k ((funext h : (fun g => e g) = compare k) ▸ e.surjective)

/-- The substitution cannot be the underlying algebra map of a chart
isomorphism, since that would recover even the lost vertical point. -/
theorem no_chart_iso : ¬ ∃ e : Plane k ≃ₐ[k] k[X], e.toAlgHom = impose k := by
  rintro ⟨e,h⟩
  apply lost k
  refine ⟨(verticalPoint k).comp e.symm.toAlgHom, ?_⟩
  rw [← h]
  exact AlgHom.ext fun a => congrArg (verticalPoint k) (e.symm_apply_apply a)

end SHIGURE.AxisLaw
