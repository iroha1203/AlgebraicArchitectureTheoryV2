import Formal.SHIGURE.Part6.RepairObservation.Conservation.Subquotients

/-! # The residual defect group of Theorem 21.17

## Implementation notes

Corestrict the face differential to its range before taking the quotient.
The input is then exactly the unknown defect promised to be repairable
in the full scope. No choice of a preimage enters its decision map.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable {W : Type*} [AddCommGroup W] [Module k W]
  (U : Submodule k V) (D : V →ₗ[k] W)

/-- The image of permitted corrections inside the full image of the differential. -/
abbrev permittedImage := U.map D.rangeRestrict

/-- The obstruction group for the prescribed input space. -/
abbrev residual := D.range ⧸ permittedImage U D

/-- The decision projection on the entire promised input space. -/
def quotientTest : D.range →ₗ[k] residual U D :=
  (permittedImage U D).mkQ

/-- All residual classes occur for some promised defect. -/
theorem quotientTest_onto : Function.Surjective (quotientTest U D) :=
  (permittedImage U D).mkQ_surjective

/-- A promised defect maps to zero just when the smaller image contains it. -/
theorem quotientTest_zero (x : D.range) :
    quotientTest U D x = 0 ↔ x.val ∈ U.map D := by
  rw [quotientTest, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, e⟩
    exact ⟨y, hy, Subtype.ext e⟩

/-- The map from all edge values to the residual defect is surjective. -/
theorem defect_onto : Function.Surjective ((quotientTest U D).comp D.rangeRestrict) :=
  (quotientTest_onto U D).comp D.surjective_rangeRestrict

/-- The kernel of the residual defect on all edges is exactly the sum
of closed and permitted corrections. -/
theorem defect_zero (x : V) :
    quotientTest U D (D.rangeRestrict x) = 0 ↔ x ∈ D.ker ⊔ U := by
  rw [quotientTest_zero]
  change x ∈ (U.map D).comap D ↔ _
  rw [Submodule.comap_map_eq, sup_comm]

/-- The last successive quotient is the residual defect group. -/
def defectEquiv : last U D.ker ≃ₗ[k] residual U D :=
  compare _ _ (toLast_onto U D.ker) (defect_onto U D)
    fun x => (toLast_zero U D.ker x).trans (defect_zero U D x).symm

/-- On an edge representative the final comparison reads its actual differential. -/
theorem defectEquiv_apply (x : V) :
    defectEquiv U D (toLast U D.ker x) = quotientTest U D (D.rangeRestrict x) :=
  compare_apply _ _ _ _ _ x

end SHIGURE.Ariadne.Conservation
