import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext

/-! # Original adjacent changes and long composites of the proper retained coefficient square -/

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

/-- Use the given algebra map to fix the target datum for reading adjacent edges of the retained
square in Theorem 7.7. -/
private abbrev changedData := (fixedDataChange b).obj D

local notation "changed" => changedData R D b
local notation "records[" U "," trees "," Q "," data "]" =>
  retainedRawArrowEquiv ident U names (@kept) trees Q data
local notation "restrict[" Q "," data "]" =>
  nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) Q data
local notation "coefficient[" U "," trees "]" =>
  totalCoefficientChange ident U names (@kept) trees b D
local notation "semantic[" C "," tree "," Q "," data "]" =>
  Total ident C names (@kept) tree Q data

local notation "actualChi" =>
  nestedContextCoefficientIso ident inside names (@kept) (@treesU) (@treesV) b D

/-- At each adjacent edge, both actual routes transport the original edge
with its original endpoint identifications, and the native χ commutes with it. -/
theorem retainedRawNestedCoefficient_adjacent {n : ℕ}
    (X : retainedRawPaths ident names (@kept) V (@treesV) R D n) (i : Fin n) :
    type_of% (RawArrowPaths.mixed_adjacent
      (A := semantic[V, (@treesV), R, D]) (B := semantic[U, (@treesU), R, D])
      (M := semantic[V, (@treesV), S, changed]) (N := semantic[U, (@treesU), S, changed])
      (records[V, (@treesV), R, D])
      (records[U, (@treesU), R, D]) (records[V, (@treesV), S, changed])
      (records[U, (@treesU), S, changed]) (restrict[R, D]) (coefficient[U, (@treesU)])
      (coefficient[V, (@treesV)]) (restrict[S, changed]) actualChi X i) :=
  RawArrowPaths.mixed_adjacent
    (A := semantic[V, (@treesV), R, D]) (B := semantic[U, (@treesU), R, D])
    (M := semantic[V, (@treesV), S, changed]) (N := semantic[U, (@treesU), S, changed])
    (records[V, (@treesV), R, D])
    (records[U, (@treesU), R, D]) (records[V, (@treesV), S, changed])
    (records[U, (@treesU), S, changed]) (restrict[R, D]) (coefficient[U, (@treesU)])
    (coefficient[V, (@treesV)]) (restrict[S, changed]) actualChi X i

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
