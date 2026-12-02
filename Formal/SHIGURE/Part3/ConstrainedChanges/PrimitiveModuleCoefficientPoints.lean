import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveModuleCoefficientData
import Mathlib.Data.ZMod.Defs

/-! # Reduction of a based primitive state modulo two

The integer and two-element coefficient fibers have different underlying
carriers. The based comparison identifies the target with the extension of
the source and transports the multiplication state across this identification.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveModuleCoefficients

open CategoryTheory

/-- The structure morphism of the two-element integer algebra. -/
abbrev modTwo : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ (ZMod 2) :=
  coefficientStructureMap _

/-- The old and new underlying carriers cannot be put in bijection. -/
theorem modTwo_no_carrier_equiv : ¬Nonempty (ℤ ≃ ZMod 2) := by
  rintro ⟨e⟩
  exact Infinite.not_finite (Finite.of_injective e e.injective)

/-- At the scalar one both original states are identities. Their comparison is the actual
based isomorphism from the new regular module to the extended old module. -/
theorem modTwo_identity_states :
    scalarState (CommAlgCat.of ℤ ℤ) 1 = 𝟙 _ ∧
      scalarState (CommAlgCat.of ℤ (ZMod 2)) (modTwo.hom 1) = 𝟙 _ ∧
      𝟙 (regular (CommAlgCat.of ℤ (ZMod 2))) ≫ (scalarIso modTwo).hom =
        (scalarIso modTwo).hom ≫ (moduleFamily.map modTwo.toLoc).toFunctor.map
          (𝟙 (regular (CommAlgCat.of ℤ ℤ))) := by
  have newState : scalarState (CommAlgCat.of ℤ (ZMod 2)) (modTwo.hom 1) = 𝟙 _ := by
    rw [map_one, scalarState_one]
  exact ⟨scalarState_one _, newState, by
    simpa only [newState, scalarState_one] using scalarState_square modTwo 1⟩

end SHIGURE.ConstrainedChanges.PrimitiveModuleCoefficients
