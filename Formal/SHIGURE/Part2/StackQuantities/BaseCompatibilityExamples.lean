import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore
import Mathlib.Data.ZMod.Basic

/-! # Actual positive and negative coefficient-base compatibility examples

Both structures live over the represented integer scheme and use the genuine
coefficient scheme Spec (ℤ × ℤ). One always chooses its first component; the
other switches to its second component on tests whose sections have 2 = 0.
The original base compatibility equation fails on the actual reduction map
Spec (ZMod 2) → Spec ℤ, detected by the coefficient (1, 0).
-/

noncomputable section
namespace SHIGURE.StackQuantities.Examples
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite

/-- The represented integer scheme supplies actual arithmetic test objects. -/
abbrev baseCompatibilityStack := StackGeometry.representedScheme (Spec (CommRingCat.of ℤ))

/-- The first coefficient component is an actual map of affine schemes. -/
def firstCoefficientComponent : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ × ℤ)) :=
  Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ))

/-- The second coefficient component is an actual map of affine schemes. -/
def secondCoefficientComponent : Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (ℤ × ℤ)) :=
  Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ))

/-- Empty primitive signatures isolate the original coefficient-base equation. -/
private def coefficientBaseStructure
    (p : ∀ T : CoGrothendieck baseCompatibilityStack,
      T.base ⟶ Spec (CommRingCat.of (ℤ × ℤ))) :
    PrimitiveStructureOnStack baseCompatibilityStack (ℤ × ℤ) where
  ModuleSort := Empty
  SetSort := Empty
  linearSignature := { Symbol := Empty, source := Empty.elim, target := Empty.elim }
  setSignature := {
    Symbol := Empty
    arity := Empty.elim
    input o := Empty.elim o
    output := Empty.elim }
  moduleCarrier s := Empty.elim s
  setCarrier _ j := Empty.elim j
  setTransition _ j := Empty.elim j
  operation _ _ o := Empty.elim o
  setOperation _ o := Empty.elim o
  baseMap := p

/-- Always choosing the first coefficient component defines the positive datum. -/
def constantCoefficientStructure : PrimitiveStructureOnStack baseCompatibilityStack (ℤ × ℤ) :=
  coefficientBaseStructure (fun T => T.fiber.down.as ≫ firstCoefficientComponent)

/-- The positive datum satisfies the actual base diagram on every stack morphism. -/
theorem constantCoefficientStructure_baseCompatible : constantCoefficientStructure.BaseCompatible := by
  intro T T' f
  change f.base ≫ (T.fiber.down.as ≫ firstCoefficientComponent) =
    T'.fiber.down.as ≫ firstCoefficientComponent
  have hf : f.base ≫ T.fiber.down.as = T'.fiber.down.as :=
    (Discrete.eq_of_hom f.fiber).symm
  rw [← Category.assoc, hf]

/-- Choosing a coefficient component by the characteristic of the actual test defines the negative datum. -/
def switchingCoefficientStructure : PrimitiveStructureOnStack baseCompatibilityStack (ℤ × ℤ) := by
  classical
  exact coefficientBaseStructure (fun T => T.fiber.down.as ≫
    if (2 : Γ(T.base, ⊤)) = 0 then secondCoefficientComponent else firstCoefficientComponent)

/-- The integer identity is an actual object of the represented stack's total category. -/
def coefficientIntegerPoint : CoGrothendieck baseCompatibilityStack :=
  ⟨Spec (CommRingCat.of ℤ), ULift.up (Discrete.mk (𝟙 _))⟩

/-- Reduction modulo two is the actual affine morphism used to test compatibility. -/
def coefficientReduction : Spec (CommRingCat.of (ZMod 2)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))

/-- The reduction test is the genuine Cartesian pullback of the integer test object. -/
def coefficientBinaryPoint : CoGrothendieck baseCompatibilityStack :=
  CoGrothendieck.domainCartesianLift coefficientIntegerPoint.fiber coefficientReduction

/-- The affine section comparison detects whether two vanishes on an actual spectrum. -/
private theorem two_sections_zero_iff (R : CommRingCat) :
    (2 : Γ(Spec R, ⊤)) = 0 ↔ (2 : R) = 0 := by
  constructor
  · intro h
    simpa only [map_ofNat, map_zero] using congrArg (fun x => (Scheme.ΓSpecIso R).hom x) h
  · intro h
    simpa only [map_ofNat, map_zero] using congrArg (fun x => (Scheme.ΓSpecIso R).inv x) h

/-- The two coefficient maps stay distinct on the nonempty binary affine test. -/
private theorem coefficientReduction_components_ne :
    coefficientReduction ≫ firstCoefficientComponent ≠
      coefficientReduction ≫ secondCoefficientComponent := by
  intro h
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have e := congrArg (fun m => m.hom ((1, 0) : ℤ × ℤ)) (Spec.map_injective h)
  exact one_ne_zero (show (1 : ZMod 2) = 0 from e)

/-- Switching components fails the original base compatibility equation along actual reduction modulo two. -/
theorem switchingCoefficientStructure_not_baseCompatible :
    ¬ switchingCoefficientStructure.BaseCompatible := by
  classical
  intro compatible
  have h := compatible (CoGrothendieck.cartesianLift
    coefficientIntegerPoint.fiber coefficientReduction)
  have hℤ : (2 : Γ(Spec (CommRingCat.of ℤ), ⊤)) ≠ 0 := by
    intro hz
    have hz' : (2 : ℤ) = 0 := (two_sections_zero_iff _).mp hz
    norm_num at hz'
  have h₂ : (2 : Γ(Spec (CommRingCat.of (ZMod 2)), ⊤)) = 0 := by
    exact (two_sections_zero_iff (CommRingCat.of (ZMod 2))).mpr (ZMod.natCast_self 2)
  change coefficientReduction ≫ ((𝟙 _) ≫
      (if (2 : Γ(Spec (CommRingCat.of ℤ), ⊤)) = 0 then secondCoefficientComponent
        else firstCoefficientComponent)) =
    (coefficientReduction ≫ 𝟙 _) ≫
      (if (2 : Γ(Spec (CommRingCat.of (ZMod 2)), ⊤)) = 0 then secondCoefficientComponent
        else firstCoefficientComponent) at h
  simp only [if_neg hℤ, if_pos h₂, Category.id_comp, Category.comp_id] at h
  exact coefficientReduction_components_ne h

/-- The original predicate has both an actual arithmetic model and an actual arithmetic countermodel. -/
theorem baseCompatible_positive_negative :
    (∃ B : PrimitiveStructureOnStack baseCompatibilityStack (ℤ × ℤ), B.BaseCompatible) ∧
      (∃ B : PrimitiveStructureOnStack baseCompatibilityStack (ℤ × ℤ), ¬ B.BaseCompatible) :=
  ⟨⟨constantCoefficientStructure, constantCoefficientStructure_baseCompatible⟩,
    ⟨switchingCoefficientStructure, switchingCoefficientStructure_not_baseCompatible⟩⟩

end SHIGURE.StackQuantities.Examples
