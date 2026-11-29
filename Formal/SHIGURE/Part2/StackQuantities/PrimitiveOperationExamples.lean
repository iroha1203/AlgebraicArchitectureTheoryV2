import Formal.SHIGURE.Part2.StackQuantities.PrimitiveStructureExamples

/-! # Failure of original linear-operation preservation

Definition 6.9 requires original operations to commute with coefficient
change. Here every carrier is the same admissible structure module and
constant Boolean sheaf as in `integerBooleanStructure`, while an actual
linear operation changes from identity to zero in characteristic two.

## Implementation notes

The operation is specified independently on every test by its actual global
section ring. The arithmetic arrow `Spec (ZMod 2) → Spec ℤ` detects its
failure of preservation. No quantity module or output property is used
as part of this primitive datum.
-/

noncomputable section
namespace SHIGURE.StackQuantities.Examples

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent
open scoped Classical

/-- The same original carriers, with identity away from characteristic two and zero in characteristic two. -/
def characteristicSensitiveStructure : PrimitiveStructureOnStack integerBaseStack ℤ :=
  { integerBooleanStructure with
    operation := fun T _ _ => if (2 : Γ(T.base, ⊤)) = 0 then 0 else 𝟙 _ }

/-- Changing this operation leaves the genuine admissible primitive carriers intact. -/
theorem characteristicSensitiveStructure_admissible :
    characteristicSensitiveStructure.HasAdmissibleCarriers := integerBooleanStructure_admissible

/-- The actual arithmetic closed-fiber map used to test preservation. -/
def binaryToIntegerTest : Spec (CommRingCat.of (ZMod 2)) ⟶ integerBooleanPoint.base :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- The represented test obtained by pulling the original integer point to its closed fiber. -/
def binaryBooleanPoint : CoGrothendieck integerBaseStack :=
  CoGrothendieck.domainCartesianLift integerBooleanPoint.fiber binaryToIntegerTest

/-- The genuine Cartesian structure arrow has the arithmetic coefficient map as its base. -/
def binaryBooleanArrow : binaryBooleanPoint ⟶ integerBooleanPoint :=
  CoGrothendieck.cartesianLift integerBooleanPoint.fiber binaryToIntegerTest

/-- Integer global sections detect that two is nonzero before coefficient change. -/
private theorem integer_global_two_ne_zero : (2 : Γ(integerBooleanPoint.base, ⊤)) ≠ 0 := by
  intro h
  have value := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom h
  exact (by decide : (2 : ℤ) ≠ 0) (by simpa only [map_ofNat, map_zero] using value)

/-- Binary global sections detect that two vanishes after the arithmetic coefficient change. -/
private theorem binary_global_two_eq_zero : (2 : Γ(binaryBooleanPoint.base, ⊤)) = 0 := by
  apply (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).commRingCatIsoToRingEquiv.injective
  simpa only [map_ofNat, map_zero] using (show (2 : ZMod 2) = 0 by decide)

/-- The binary fiber's structure module remains nonzero, despite the changed primitive operation. -/
private theorem binary_unit_id_ne_zero : (𝟙 (unitModule binaryBooleanPoint.base)) ≠ 0 := by
  intro h
  have value := congrArg
    (fun m : unitModule binaryBooleanPoint.base ⟶ unitModule binaryBooleanPoint.base =>
      m.val.app (op ⊤) (1 : Γ(binaryBooleanPoint.base, ⊤))) h
  change (1 : Γ(binaryBooleanPoint.base, ⊤)) = 0 at value
  have coefficient := congrArg (Scheme.ΓSpecIso (CommRingCat.of (ZMod 2))).hom value
  exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa only [map_one, map_zero] using coefficient)

/-- Original linear-operation preservation fails on the actual nonempty binary coefficient test. -/
theorem characteristicSensitiveStructure_not_operations :
    ¬ characteristicSensitiveStructure.PreservesOperations := by
  intro h
  have square := h characteristicSensitiveStructure_admissible binaryBooleanArrow
    (fun j => (integerBooleanChart integerBooleanPoint).carriers_locallySplit j)
    (fun j => (integerBooleanChart binaryBooleanPoint).carriers_locallySplit j) PUnit.unit
  change (Scheme.Modules.pullback binaryToIntegerTest).map
      (if (2 : Γ(integerBooleanPoint.base, ⊤)) = 0 then 0 else 𝟙 _) ≫
      (RealizationFamilies.unitModulePullbackIso binaryToIntegerTest).hom =
    (RealizationFamilies.unitModulePullbackIso binaryToIntegerTest).hom ≫
      (if (2 : Γ(binaryBooleanPoint.base, ⊤)) = 0 then 0 else 𝟙 _) at square
  rw [if_neg integer_global_two_ne_zero, if_pos binary_global_two_eq_zero,
    CategoryTheory.Functor.map_id, Category.id_comp, Limits.comp_zero] at square
  apply binary_unit_id_ne_zero
  have id_zero := congrArg
    (fun m => (RealizationFamilies.unitModulePullbackIso binaryToIntegerTest).inv ≫ m) square
  simpa only [Iso.inv_hom_id, Limits.comp_zero] using id_zero

end SHIGURE.StackQuantities.Examples
