import Formal.SHIGURE.Part4.HomologicalFoundations.TransMap
import Formal.SHIGURE.Part4.HomologicalFoundations.TransExact
import Formal.SHIGURE.Part4.HomologicalFoundations.TransInjection

/-! # The sequence of differentials of a polynomial tower with coefficients (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open TensorProduct KaehlerDifferential

variable (k P Q A : Type*) [CommRing k] [CommRing P] [CommRing Q] [CommRing A]
  [Algebra k P] [Algebra k Q] [Algebra P Q] [IsScalarTower k P Q]
  [Algebra P A] [Algebra Q A] [IsScalarTower P Q A]

/-- Extend differentials of the base along P → Q, keeping A as coefficients. -/
def fromBase : Forms k P A →ₗ[A] Forms k Q A :=
  ((mapBaseChange k P Q).baseChange A).comp
    (AlgebraTensorModule.cancelBaseChange P Q A A Ω[P⁄k]).symm.toLinearMap

/-- Pass to relative differentials by killing the base differentials. -/
def toRelative : Forms k Q A →ₗ[A] Forms P Q A :=
  (KaehlerDifferential.map k P Q Q).baseChange A

/-- The first map on exact forms with a coefficient. -/
theorem fromBase_tmul (a : A) (y : P) :
    fromBase k P Q A (a ⊗ₜ D k P y) = a ⊗ₜ D k Q (algebraMap P Q y) := by
  simp only [fromBase, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul,
    mapBaseChange_tmul, one_smul, map_D]

omit [Algebra P A] [IsScalarTower P Q A] in
/-- The projection replaces absolute differentials by relative ones. -/
theorem toRelative_tmul (a : A) (y : Q) :
    toRelative k P Q A (a ⊗ₜ D k Q y) = a ⊗ₜ D P Q y := by
  rw [toRelative, LinearMap.baseChange_tmul, map_D]
  rfl

/-- Exactness with the first term expressed over P itself. -/
theorem forms_exact : Function.Exact (fromBase k P Q A) (toRelative k P Q A) := by
  intro y
  refine (exact_baseChange k P Q A y).trans ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨AlgebraTensorModule.cancelBaseChange P Q A A Ω[P⁄k] x, ?_⟩
    simp [fromBase]
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

/-- The polynomial case of the short exact sequence with arbitrary coefficients.
The splitting giving injectivity is used only in the proof. -/
theorem forms_short_exact (ι : Type*) [Algebra (MvPolynomial ι P) A]
    [IsScalarTower P (MvPolynomial ι P) A] :
    Function.Injective (fromBase k P (MvPolynomial ι P) A) ∧
    Function.Exact (fromBase k P (MvPolynomial ι P) A) (toRelative k P (MvPolynomial ι P) A) ∧
    Function.Surjective (toRelative k P (MvPolynomial ι P) A) := by
  obtain ⟨r, hr⟩ := polynomial_left_inverse k P ι
  exact ⟨(injective_baseChange_of_leftInverse k P _ A r
    (fun x => DFunLike.congr_fun hr x)).comp
      (AlgebraTensorModule.cancelBaseChange P (MvPolynomial ι P) A A Ω[P⁄k]).symm.injective,
    forms_exact k P _ A, surjective_baseChange k P _ A⟩

end SHIGURE.Transitivity
