import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawHoms
import Formal.SHIGURE.Part3.SemanticChanges.NativeRawArrowPathTransport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedNestedCoefficient
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Actual coefficient and context changes on ordinary retained primitive paths

## Implementation notes

Each edge is the original supported translation and primitive linear family.
The raw transports apply the existing total coefficient and restriction
functors, then recover the primitive records and transport their endpoint
isomorphisms. The mixed comparison is the original retained comparison lifted
through this exact evaluation. Defining the mixed comparison separately on
linear maps would repeat the existing support and naturality proofs.
-/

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

local notation "records[" U "," trees "," R "," D "]" =>
  retainedRawArrowEquiv ident U names (@kept) trees R D

section OneContext

variable (U : ChosenContextFamily ident)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

/-- Actual retained primitive changes and both original endpoint isomorphisms. -/
abbrev retainedRawPaths (n : ℕ) :=
  RawArrowPaths.Paths (records[U, (@trees), R, D]) n

/-- Original complete retained paths evaluate in the same actual fixed total category. -/
def retainedRawPathsEquivalence (n : ℕ) :=
  RawArrowPaths.pathEquivalence (records[U, (@trees), R, D]) n

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "coeff" => totalCoefficientChange ident U names (@kept) (@trees) b D

/-- The existing whole coefficient action transports every retained raw edge, glue and comparison. -/
def retainedRawCoefficientPaths (n : ℕ) :=
  RawArrowPaths.map (records[U, (@trees), R, D])
    (records[U, (@trees), S, ((fixedDataChange b).obj D)]) coeff n

/-- The raw coefficient action evaluates as the original whole coefficient action. -/
def retainedRawCoefficientPaths_evaluation (n : ℕ) :=
  RawArrowPaths.map_evaluation (records[U, (@trees), R, D])
    (records[U, (@trees), S, ((fixedDataChange b).obj D)]) coeff n

end OneContext

section TwoContexts

variable {U V : ChosenContextFamily ident} (inside : U ≤ V)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (U.val i)) (U.val l))
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i))
      (B := A.presentation i) (names i) (names i) (V.val i)) (V.val l))
  (R : CommAlgCat.{u} k) (D : TensorStructure R K)

local notation "restrict[" Q "," A "]" =>
  nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) Q A

/-- The actual supported restriction transports every retained raw edge and comparison. -/
def retainedRawContextPaths (n : ℕ) :=
  RawArrowPaths.map (records[V, (@treesV), R, D]) (records[U, (@treesU), R, D])
    (restrict[R, D]) n

/-- The raw restriction evaluates as the original whole context restriction. -/
def retainedRawContextPaths_evaluation (n : ℕ) :=
  RawArrowPaths.map_evaluation (records[V, (@treesV), R, D]) (records[U, (@treesU), R, D])
    (restrict[R, D]) n

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "coefficient[" C "," tree "]" => totalCoefficientChange ident C names (@kept) tree b D
/-- Use the image of the shared tensor datum under the given algebra map as the fixed structure for
restriction after scalar change in Theorem 7.7. -/
private abbrev changedData := (fixedDataChange b).obj D

local notation "changed" => changedData R D b
local notation "restrictPaths[" Q "," A "]" =>
  retainedRawContextPaths ident names (@kept) inside (@treesU) (@treesV) Q A
local notation "coefficientPaths[" C "," tree "]" =>
  retainedRawCoefficientPaths ident names (@kept) C tree R D b
local notation "readRestrict[" Q "," A "]" =>
  retainedRawContextPaths_evaluation ident names (@kept) inside (@treesU) (@treesV) Q A
local notation "readCoefficient[" C "," tree "]" =>
  retainedRawCoefficientPaths_evaluation ident names (@kept) C tree R D b

/-- Lift the mixed comparison of Setup 7.1 to the nerve of Theorem 7.7 using composition
isomorphisms for the two supported routes. -/
private noncomputable abbrev retainedMixedComparison (n : ℕ) :=
  (changeNerveMapComp (restrict[R, D]) (coefficient[U, (@treesU)]) n).symm ≪≫
    changeNerveMapIso (nestedContextCoefficientIso ident inside names (@kept)
      (@treesU) (@treesV) b D) n ≪≫
    changeNerveMapComp (coefficient[V, (@treesV)]) (restrict[S, changed]) n

/-- Restriction then coefficient change and coefficient change then
restriction compare on the same original whole raw paths. -/
def retainedRawNestedCoefficientChi (n : ℕ) :
    restrictPaths[R, D] n ⋙ coefficientPaths[U, (@treesU)] n ≅
      coefficientPaths[V, (@treesV)] n ⋙ restrictPaths[S, changed] n :=
  EvaluatedTransport.lift
    (Functor.FullyFaithful.ofFullyFaithful
      (retainedRawPathsEquivalence ident names (@kept) U (@treesU) S changed n).functor)
    (EvaluatedTransport.paste (readRestrict[R, D] n) (readCoefficient[U, (@treesU)] n))
    (EvaluatedTransport.paste (readCoefficient[V, (@treesV)] n) (readRestrict[S, changed] n))
    (retainedMixedComparison ident names (@kept) inside (@treesU) (@treesV) R D b n)

/-- The mixed comparison evaluates to the original retained χ at every vertex and on every edge. -/
theorem retainedRawNestedCoefficientChi_paste (n : ℕ) :
    type_of% (EvaluatedTransport.lift_paste
      (Functor.FullyFaithful.ofFullyFaithful
        (retainedRawPathsEquivalence ident names (@kept) U (@treesU) S changed n).functor)
      (EvaluatedTransport.paste (readRestrict[R, D] n) (readCoefficient[U, (@treesU)] n))
      (EvaluatedTransport.paste (readCoefficient[V, (@treesV)] n) (readRestrict[S, changed] n))
      (retainedMixedComparison ident names (@kept) inside (@treesU) (@treesV) R D b n)) :=
  EvaluatedTransport.lift_paste
    (Functor.FullyFaithful.ofFullyFaithful
      (retainedRawPathsEquivalence ident names (@kept) U (@treesU) S changed n).functor)
    (EvaluatedTransport.paste (readRestrict[R, D] n) (readCoefficient[U, (@treesU)] n))
    (EvaluatedTransport.paste (readCoefficient[V, (@treesV)] n) (readRestrict[S, changed] n))
    (retainedMixedComparison ident names (@kept) inside (@treesU) (@treesV) R D b n)

end TwoContexts
end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
