import Formal.SHIGURE.Part4.DoubleDescent.PolySupportExample

/-! # Scalar equations on the state line of Setting 10.1 -/

noncomputable section
namespace SHIGURE.PolySupport.Example
open CategoryTheory PolynomialRealizations PolyDecl.Example SheafPolynomialBasicExamples

/-- Vary the scalar in the Chapter 7 Law while retaining the support and
the reflexive ordinary equation from `written true`. -/
def withScalar (n : ℤ) : Written ℤ presentation :=
  { written true with
    scalar := fun _ => ⟨[state], state, ⟨.smul n (.var .here), .var .here⟩⟩ }

/-- In Setting 10.1 the scalar part of `Holds` distinguishes the two Laws on
the same state line. The unit point over Spec ℤ witnesses failure for zero. -/
theorem scalar_contrast :
    Holds coeff (withScalar 1) model ∧ ¬ Holds coeff (withScalar 0) model := by
  refine ⟨contrast.1, ?_⟩
  intro h
  have hx : (model.str.arithmetic coeff (𝟙 base)).scale state 0 unitPoint = unitPoint :=
    h.2 () base (𝟙 base) (Assignment.cons unitPoint Assignment.empty)
  have e := congrArg (modulePointTopEquiv (model.str.carrier state) (𝟙 base)) hx
  rw [SheafPolynomialStructure.arithmetic_scale, map_zero, map_zero, zero_smul] at e
  apply unitPoint_ne_zero
  apply (modulePointTopEquiv (model.str.carrier state) (𝟙 base)).injective
  rw [← e, modulePointTopEquiv_apply]
  rfl

end SHIGURE.PolySupport.Example
