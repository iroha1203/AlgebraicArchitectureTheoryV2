import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolOne
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionPairTest
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # The class of the original right hand side in Proposition 13.7 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory Exhaustion Exhaustion.Equations Exhaustion.Equations.Protocol CountableTower
namespace Prefix

/-- The actual two-term complex of the infinite row system. -/
abbrev globalComplex := regrade.obj (full (rows ℤ))

/-- Send an integer sequence to its obstruction in the original complex. -/
def classMap : (ℕ → ℤ) →ₗ[ℤ] globalComplex.homology 1 :=
  { Pair.obstruction (global (rows ℤ)) with
    map_smul' := fun z x => by
      exact (map_zsmul (Pair.obstruction (global (rows ℤ))) z x).trans
        (int_smul_eq_zsmul (globalComplex.homology 1).isModule z _).symm }

/-- On representatives the cokernel relations are exactly the shift differences. -/
theorem class_zero (b : ℕ → ℤ) :
    classMap b = 0 ↔ (Submodule.Quotient.mk b : LimOne (M := fun _ => ℤ) (doubling ℤ)) = 0 := by
  rw [class_eq_zero_iff]
  change Pair.obstruction (global (rows ℤ)) b = 0 ↔ _
  rw [Pair.zero_iff]
  apply exists_congr
  intro x
  rw [funext_iff]
  simp only [equation,doubling_apply]

/-- Pass from the explicit quotient by doubling to actual degree-one cohomology. -/
def fromQuotient : LimOne (M := fun _ => ℤ) (doubling ℤ) →ₗ[ℤ] globalComplex.homology 1 :=
  (LinearMap.range (shiftDifference (M := fun _ => ℤ) (doubling ℤ))).liftQ classMap fun b hb =>
    (class_zero b).mpr (by rw [Submodule.Quotient.mk_eq_zero]; exact hb)

/-- Equation (13.6) starts with the same cokernel, including on representatives. -/
def quotientIso : LimOne (M := fun _ => ℤ) (doubling ℤ) ≃ₗ[ℤ] globalComplex.homology 1 := by
  apply LinearEquiv.ofBijective fromQuotient
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (class_zero b).mp hx
  · intro q
    obtain ⟨b,rfl⟩ := Pair.onto (global (rows ℤ)) q
    exact ⟨Submodule.Quotient.mk b,rfl⟩

/-- Each sequence, in particular the alternating sequence, represents itself. -/
theorem quotient_apply (b : ℕ → ℤ) :
    quotientIso (Submodule.Quotient.mk b) = classMap b := rfl

end Prefix

end SHIGURE.Protocol
