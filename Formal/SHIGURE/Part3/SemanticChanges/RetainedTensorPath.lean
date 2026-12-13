import Formal.SHIGURE.Part3.SemanticChanges.RetainedTensorNerve
import Formal.SHIGURE.Part3.SemanticChanges.RetainedPathReadback

/-! # Reading the primitive ordinary tensor interchange in the original family -/

universe u j h x

noncomputable section
namespace SHIGURE.SemanticChanges

open CategoryTheory

namespace TensorTheory.FixedRetained

open TensorRealization

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  {U V : ChosenContextFamily ident} (inside : U ≤ V)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (V.val i)) (V.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K) {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "changed" => Functor.obj (fixedDataChange b) D
local notation "readRestrict[" Q "," d "]" =>
  retainedRawContextPaths_evaluation ident names (@kept) inside (@treesU) (@treesV) Q d
local notation "readCoeff[" W "," t "]" =>
  retainedRawCoefficientPaths_evaluation ident names (@kept) W t R D b
local notation "rawChi" =>
  retainedRawNestedCoefficientChi ident names (@kept) inside (@treesU) (@treesV) R D b
local notation "diagram" =>
  retainedTensorDiagram ident names (@kept) inside (@treesU) (@treesV) R D b
local notation "before[" n "]" =>
  EvaluatedTransport.paste (readRestrict[R, D] n) (readCoeff[U, (@treesU)] n)
local notation "after[" n "]" =>
  EvaluatedTransport.paste (readCoeff[V, (@treesV)] n) (readRestrict[S, changed] n)

/-- Theorems 7.6–7.7. For the supported nested contexts and any coefficient
map, the original raw interchange reads as the naturality of the coefficient
family comparison on entire paths, including their comparisons. -/
theorem retainedRawNestedCoefficientChi_readback (n : ℕ) :
    RetainedFamilyDiagram.ReadsPath diagram n (rawChi n) (before[n]) (after[n]) :=
  RetainedFamilyDiagram.path_readback diagram n (rawChi n) (before[n]) (after[n])
    (retainedRawNestedCoefficientChi_paste ident names (@kept) inside (@treesU) (@treesV) R D b n)

end TensorTheory.FixedRetained
end SHIGURE.SemanticChanges
