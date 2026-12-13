import Formal.SHIGURE.Part3.SemanticChanges.RetainedTensorNerve
import Formal.SHIGURE.Part3.SemanticChanges.RetainedScalarLaws

/-! # Scalar unit and tower for the ordinary retained interchange -/

universe u j h x

noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization RetainedFamilyDiagram

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))

variable {U V : ChosenContextFamily ident} (inside : U ≤ V)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (V.val i)) (V.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

local notation "diagram[" Q "," d "," b "]" =>
  retainedTensorDiagram ident names (@kept) inside (@treesU) (@treesV) Q d b

variable {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T)
  {n : ℕ} (X : ChangeNerveGroupoid (Total ident V names (@kept) (@treesV) R D) n)

local notation "secondStage" =>
  diagram[S, Functor.obj (fixedDataChange b) D, c]

/-- Theorem 7.6. The actual retained comparison at identity
uses the unit of scalar extension on the original restricted theories. -/
theorem retainedTensor_scalarUnit :
    ScalarUnit (diagram[R, D, 𝟙 R]) X :=
  scalarUnit (diagram[R, D, 𝟙 R]) X

/-- Theorem 7.7. Both stages use the retained context comparison,
with the second applied to the image of the actual input chain. -/
theorem retainedTensor_scalarTower :
    ScalarTower (diagram[R, D, b]) secondStage (diagram[R, D, b ≫ c]) rfl rfl X :=
  scalarTower (diagram[R, D, b]) secondStage (diagram[R, D, b ≫ c]) rfl rfl X

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
