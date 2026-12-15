import Formal.SHIGURE.Part4.DeformationsObstructions.JointExampleLaw
import Formal.SHIGURE.Part4.DeformationsObstructions.AxesTor
import Formal.SHIGURE.Part4.DeformationsObstructions.AxesClassical

/-! # Both intersections of Example 12.10 from primitive inputs -/

noncomputable section
namespace SHIGURE.LawIntersection.Family
open Polynomial CategoryTheory Axes
universe u
variable (k : Type u) [Field k] {sig : Signature.{u}} (A : Structure sig)

/-- Repeating the same primitive equation gives a common solution but fails
the quasi-isomorphism test. -/
theorem repeated :
    let F := coordinate k A (X : k[X])
    Nonempty (F.Solutions F k) ∧ ¬ QuasiIso (comparison F.ideal F.ideal) := by
  intro F
  constructor
  · refine ⟨aeval (0 : k), (F.test F _).mpr ?_⟩
    rw [coordinates_iff, aeval_X]
    exact ⟨rfl, rfl⟩
  · have h : F.ideal = origin k := (coordinate_ideal k A _).trans (origin_eq k).symm
    rw [h]
    exact (point_and_tor k).2

/-- The same quantity test in distinct coordinates gives a common solution
and a quasi-isomorphism for the two axes. -/
theorem distinct :
    let F := coordinate k A (C X : k[X][X])
    let G := coordinate k A (X : k[X][X])
    Nonempty (F.Solutions G k) ∧ QuasiIso (comparison F.ideal G.ideal) := by
  intro F G
  have hx : F.ideal = horizontal k := (coordinate_ideal k A _).trans (horizontal_eq k).symm
  have hy : G.ideal = vertical k := coordinate_ideal k A _
  constructor
  · apply Nonempty.map (F.points G).symm
    rw [hx, hy]
    exact ⟨(planePoint k).toAlgHom⟩
  · rw [hx, hy]
    exact plane_comparison k

end SHIGURE.LawIntersection.Family
