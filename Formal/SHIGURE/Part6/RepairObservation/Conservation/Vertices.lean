import Formal.SHIGURE.Part6.RepairObservation.Conservation.Subquotients

/-! # The parameter term of the three-term conservation law

## Implementation notes

Use the inverse-image condition at degree zero. Keeping the actual inclusion
as a parameter allows the domain quotient to remain the native one from (11.4).
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B]
  (U : Submodule k V) (d : A →ₗ[k] V) (ι : B →ₗ[k] A)

/-- A parameter determines a change of frozen edge values. -/
def parameterMap : A →ₗ[k] layer U d.range :=
  (toLayer U d.range).comp d.rangeRestrict

/-- A parameter gives its old differential followed by projection. -/
theorem parameterMap_val (x : A) : (parameterMap U d x).val = U.mkQ (d x) := rfl

/-- All frozen changes are obtained from parameters. -/
theorem parameterMap_onto : Function.Surjective (parameterMap U d) :=
  (toLayer_onto U d.range).comp d.surjective_rangeRestrict

/-- A parameter is lost in the projection exactly when its change is permitted. -/
theorem parameterMap_zero (x : A) : parameterMap U d x = 0 ↔ d x ∈ U := by
  rw [Subtype.ext_iff]
  exact Submodule.Quotient.mk_eq_zero U

/-- The first successive quotient is the quotient of parameter spaces. -/
def parameterEquiv (hinv : ∀ x, x ∈ ι.range ↔ d x ∈ U) :
    (A ⧸ ι.range) ≃ₗ[k] layer U d.range :=
  compare _ _ ι.range.mkQ_surjective (parameterMap_onto U d) fun x => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, parameterMap_zero]
    exact hinv x

/-- The parameter comparison retains the actual change on frozen edges. -/
theorem parameterEquiv_apply (hinv : ∀ x, x ∈ ι.range ↔ d x ∈ U) (x : A) :
    parameterEquiv U d ι hinv (ι.range.mkQ x) = parameterMap U d x :=
  compare_apply _ _ _ _ _ x

end SHIGURE.Ariadne.Conservation
