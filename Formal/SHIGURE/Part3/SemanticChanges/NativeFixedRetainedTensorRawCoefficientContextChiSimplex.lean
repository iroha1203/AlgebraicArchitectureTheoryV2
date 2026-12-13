import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexRouteComparison

/-! # Ordinal naturality of the actual proper retained mixed comparison -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization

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

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

/-- Fix the transported shared datum at the target of the algebra map when comparing ordinal
reindexing with the mixed square of Theorem 7.7. -/
private abbrev changedData := (fixedDataChange b).obj D

local notation "changed" => changedData R D b
local notation "records[" U "," trees "," Q "," data "]" =>
  retainedRawPathsEquivalence ident names (@kept) U trees Q data
local notation "restrictPaths[" Q "," A "]" =>
  retainedRawContextPaths ident names (@kept) inside (@treesU) (@treesV) Q A
local notation "coefficientPaths[" C "," tree "]" =>
  retainedRawCoefficientPaths ident names (@kept) C tree R D b
local notation "readRestrict[" Q "," A "]" =>
  retainedRawContextPaths_evaluation ident names (@kept) inside (@treesU) (@treesV) Q A
local notation "readCoefficient[" C "," tree "]" =>
  retainedRawCoefficientPaths_evaluation ident names (@kept) C tree R D b
local notation "restrict[" Q "," data "]" =>
  nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) Q data
local notation "coefficient[" C "," tree "]" =>
  totalCoefficientChange ident C names (@kept) tree b D

local notation "sourceEvaluation" => records[V, (@treesV), R, D]
local notation "targetEvaluation" => records[U, (@treesU), S, changed]
local notation "rawLeft" => fun n => restrictPaths[R, D] n ⋙ coefficientPaths[U, (@treesU)] n
local notation "rawRight" => fun n => coefficientPaths[V, (@treesV)] n ⋙ restrictPaths[S, changed] n
local notation "readLeft" => fun n =>
  EvaluatedTransport.paste (readRestrict[R, D] n) (readCoefficient[U, (@treesU)] n)
local notation "readRight" => fun n =>
  EvaluatedTransport.paste (readCoefficient[V, (@treesV)] n) (readRestrict[S, changed] n)
local notation "actualChi" =>
  nestedContextCoefficientIso ident inside names (@kept) (@treesU) (@treesV) b D
local notation "rawChi" =>
  retainedRawNestedCoefficientChi ident names (@kept) inside (@treesU) (@treesV) R D b

/-- The two reindexings of the original proper retained mixed comparison agree
at every degree on the actual raw paths and all their comparisons. -/
theorem retainedRawNestedCoefficientChi_simplex {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportRouteComparisonSimplexLaw sourceEvaluation targetEvaluation
      (restrict[R, D]) (coefficient[U, (@treesU)]) (coefficient[V, (@treesV)]) (restrict[S, changed])
      rawLeft rawRight readLeft readRight rawChi θ :=
  evaluatedTransportRouteComparison_simplex sourceEvaluation targetEvaluation
    (restrict[R, D]) (coefficient[U, (@treesU)]) (coefficient[V, (@treesV)]) (restrict[S, changed])
    rawLeft rawRight readLeft readRight actualChi θ

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
