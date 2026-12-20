import Formal.SHIGURE.Part6.RepairObservation.Linear.Equation
import Formal.SHIGURE.Part5.Diagnostics.PeriodPair
import Formal.SHIGURE.Part5.Diagnostics.Three

/-! # The residual as an actual class of the two-term complex

Section 21.2. The degree-one class constructed here can be evaluated by
the period pairing of Theorem 16.15.

## Implementation notes

Use the integer-graded complex of Chapter 16 with a zero third term.
The two modules belong to the same category of modules. The scalar field
and the parameter space may live in other universes. The comparison is
induced by the class map on the actual right hand side.
-/

noncomputable section
namespace SHIGURE.Correction

open CategoryTheory Diagnostic
open scoped ZeroObject

universe u
variable {R V : Type*} {H Y : Type u} [Field R] [AddCommGroup V] [Module R V]
  [AddCommGroup H] [Module R H] [AddCommGroup Y] [Module R Y] (E : Correction R V H Y)

/-- The two-term differential, with a zero target for the next arrow. -/
def short : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom E.D)
    (0 : ModuleCat.of R Y ⟶ (0 : ModuleCat.{u} R)) (Limits.comp_zero)

/-- Place corrections in degree zero and residuals in degree one. -/
def complex : CochainComplex (ModuleCat.{u} R) ℤ := Three.complex E.short

/-- The first differential is exactly the scoped correction operator. -/
theorem complex_zero : E.complex.d 0 1 = ModuleCat.ofHom E.D :=
  Three.d_zero _

/-- Every residual is closed. -/
theorem complex_one : E.complex.d 1 2 = 0 := Three.d_one _

/-- Interpret a residual as a cocycle. -/
def closed : Y →ₗ[R] Period.Closed E.complex 1 where
  toFun y := ⟨y, by
    rw [LinearMap.mem_ker]
    change (E.complex.d 1 2).hom y = 0
    rw [E.complex_one]
    rfl⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The underlying residual is unchanged. -/
theorem closed_val (y : Y) : (E.closed y).val = y := rfl

/-- Map to the homology object used in Theorem 16.15. -/
def residualClass : Y →ₗ[R] E.complex.homology 1 :=
  (Diagnostic.classOf E.complex 1).comp E.closed

/-- Every first cohomology class comes from an original residual. -/
theorem residualClass_surjective : Function.Surjective E.residualClass := by
  intro a
  obtain ⟨x, rfl⟩ := classOf_surjective E.complex 1 a
  exact ⟨x.val, rfl⟩

/-- Its kernel is precisely the corrections allowed in this scope. -/
theorem residualClass_ker : E.residualClass.ker = E.D.range := by
  ext y
  rw [LinearMap.mem_ker, residualClass, LinearMap.comp_apply, classOf_eq_zero_iff]
  change y ∈ LinearMap.range (E.complex.d 0 1).hom ↔ _
  rw [E.complex_zero]
  rfl

/-- Section 21.2. The cokernel is the actual first cohomology. -/
def cohomology : (Y ⧸ E.D.range) ≃ₗ[R] E.complex.homology 1 :=
  (Submodule.quotEquivOfEq _ _ E.residualClass_ker.symm).trans
    (E.residualClass.quotKerEquivOfSurjective E.residualClass_surjective)

/-- The identified class is represented by the original affine right hand side. -/
theorem cohomology_obstruction (v : V) :
    E.cohomology (E.obstruction v) =
      Diagnostic.classOf E.complex 1 (E.closed (E.rhs v)) := rfl

end SHIGURE.Correction
