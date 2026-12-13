import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeLocalFreeness
import Formal.SHIGURE.Part2.MinimalScheme.HomBundle
import Formal.SHIGURE.Part2.Schemes.ModuleTensorCoherence

/-! # The actual bounded symmetric coefficient sheaf

The input dual is the existing local Hom dual, each symmetric degree is
sheafified on the real opens, and the finite coproduct and output tensor
are taken in the category of actual module sheaves.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent MinimalScheme
open scoped TensorProduct

variable {X : Scheme.{u}}

/-- The finite sum of the actual homogeneous degrees of the actual input dual. -/
def boundedSymmetricDualSheaf (E : X.Modules) (d : ℕ) : X.Modules :=
  ∐ (fun i : ULift.{u} (Fin (d+1)) => symmetricDegreeSheaf (dualModule E) i.down.val)

/-- The intrinsic coefficient sheaf for degree-bounded polynomial operations. -/
def symmetricCoefficientSheaf (E F : X.Modules) (d : ℕ) : X.Modules :=
  tensorModule F (boundedSymmetricDualSheaf E d)

/-- Each original symmetric degree includes in the finite bounded sum. -/
def symmetricDegreeBoundedInclusion (E : X.Modules) (d : ℕ) (i : Fin (d+1)) :
    symmetricDegreeSheaf (dualModule E) i.val ⟶ boundedSymmetricDualSheaf E d :=
  Sigma.ι (fun j : ULift.{u} (Fin (d+1)) => symmetricDegreeSheaf (dualModule E) j.down.val) ⟨i⟩

/-- Include one actual output-valued symmetric coefficient in the full sheaf. -/
def symmetricCoefficientSummand (E F : X.Modules) (d : ℕ) (i : Fin (d+1)) :
    tensorModule F (symmetricDegreeSheaf (dualModule E) i.val) ⟶
      symmetricCoefficientSheaf E F d :=
  tensorModuleMap (𝟙 F) (symmetricDegreeBoundedInclusion E d i)

/-- A pure coefficient is a genuine local section of the output tensor sheaf. -/
def symmetricCoefficientPure (E F : X.Modules) (d : ℕ) (i : Fin (d+1))
    (U : X.Opensᵒᵖ) (y : F.val.obj U)
    (x : ULift.{u} (Fin i.val) → (dualModule E).val.obj U) :
    (symmetricCoefficientSheaf E F d).val.obj U :=
  SchemeDescent.tensorModulePure F (boundedSymmetricDualSheaf E d) U y
    ((symmetricDegreeBoundedInclusion E d i).val.app U
      (symmetricDegreePure (dualModule E) i.val U x))

/-- Finite local freeness of the module passes to each symmetric degree and then to the bounded sum
in Proposition 7.9(3). -/
private theorem finiteDegreeSum_finiteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (d : ℕ) :
    IsFiniteLocallyFreeModule (∐ fun i : ULift.{u} (Fin (d+1)) => symmetricDegreeSheaf M i.down.val) :=
  coproduct_finiteLocallyFree (fun i : ULift.{u} (Fin (d+1)) => symmetricDegreeSheaf M i.down.val)
    (fun i => symmetricDegreeSheaf_finiteLocallyFree M hM i.down.val)

/-- Finite local freeness of the input gives finite local freeness of every bounded dual degree. -/
theorem boundedSymmetricDualSheaf_finiteLocallyFree (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) :
    IsFiniteLocallyFreeModule (boundedSymmetricDualSheaf E d) :=
  finiteDegreeSum_finiteLocallyFree (dualModule E) (dualModule_isFiniteLocallyFree E hE) d

/-- The true coefficient sheaf is finite locally free, generated from the original two carriers. -/
theorem symmetricCoefficientSheaf_finiteLocallyFree (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    IsFiniteLocallyFreeModule (symmetricCoefficientSheaf E F d) :=
  tensorModule_finiteLocallyFree hF (boundedSymmetricDualSheaf_finiteLocallyFree E hE d)

/-- In particular the coefficient sheaf has its actual quasi-coherent affine presentations. -/
theorem symmetricCoefficientSheaf_quasiCoherent (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    IsQuasiCoherentModule (symmetricCoefficientSheaf E F d) :=
  (symmetricCoefficientSheaf_finiteLocallyFree E F hE hF d).quasiCoherent

end SHIGURE.PolynomialRealizations
