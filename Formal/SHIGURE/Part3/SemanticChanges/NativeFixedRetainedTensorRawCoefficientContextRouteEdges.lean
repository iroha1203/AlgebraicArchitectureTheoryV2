import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCompositeEdges

/-! # Both actual retained transport orders read the original long edge -/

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

/-- For nested supported contexts in Theorem 7.7, index both long-edge readouts by the same scalar
extension of the fixed tensor structure. -/
private abbrev changedData := (fixedDataChange b).obj D

local notation "changed" => changedData R D b
local notation "restrict[" Q "," data "]" =>
  nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) Q data
local notation "coefficient[" U "," trees "]" =>
  totalCoefficientChange ident U names (@kept) trees b D
local notation "readContext[" Q "," data "]" =>
  retainedRawContextPaths_evaluation ident names (@kept) inside (@treesU) (@treesV) Q data
local notation "readCoefficient[" U "," trees "]" =>
  retainedRawCoefficientPaths_evaluation ident names (@kept) U trees R D b
local notation "semantic[" C "," tree "," Q "," data "]" =>
  Total ident C names (@kept) tree Q data
local notation "paths[" C "," tree "," Q "," data "," n "]" =>
  retainedRawPaths ident names (@kept) C tree Q data n

/-- Read the long edge under proper restriction followed by the actual coefficient map. -/
theorem retainedRawNestedCoefficient_left_edge {n : ℕ}
    (X : paths[V, (@treesV), R, D, n]) (i j : Fin (n + 1)) (h : i ≤ j) :
    type_of% (evaluatedTransport_comp_edge
      (C := semantic[V, (@treesV), R, D]) (D := semantic[U, (@treesU), R, D])
      (P := semantic[U, (@treesU), S, changed]) (X := paths[V, (@treesV), R, D, n])
      (Y := paths[U, (@treesU), S, changed, n]) (restrict[R, D]) (coefficient[U, (@treesU)])
      (EvaluatedTransport.paste (readContext[R, D] n) (readCoefficient[U, (@treesU)] n)) X i j h) :=
  evaluatedTransport_comp_edge
    (C := semantic[V, (@treesV), R, D]) (D := semantic[U, (@treesU), R, D])
    (P := semantic[U, (@treesU), S, changed]) (X := paths[V, (@treesV), R, D, n])
    (Y := paths[U, (@treesU), S, changed, n]) (restrict[R, D]) (coefficient[U, (@treesU)])
    (EvaluatedTransport.paste (readContext[R, D] n) (readCoefficient[U, (@treesU)] n)) X i j h

/-- Read the same original composite under the actual coefficient map followed by proper restriction. -/
theorem retainedRawNestedCoefficient_right_edge {n : ℕ}
    (X : paths[V, (@treesV), R, D, n]) (i j : Fin (n + 1)) (h : i ≤ j) :
    type_of% (evaluatedTransport_comp_edge
      (C := semantic[V, (@treesV), R, D]) (D := semantic[V, (@treesV), S, changed])
      (P := semantic[U, (@treesU), S, changed]) (X := paths[V, (@treesV), R, D, n])
      (Y := paths[U, (@treesU), S, changed, n]) (coefficient[V, (@treesV)]) (restrict[S, changed])
      (EvaluatedTransport.paste (readCoefficient[V, (@treesV)] n) (readContext[S, changed] n)) X i j h) :=
  evaluatedTransport_comp_edge
    (C := semantic[V, (@treesV), R, D]) (D := semantic[V, (@treesV), S, changed])
    (P := semantic[U, (@treesU), S, changed]) (X := paths[V, (@treesV), R, D, n])
    (Y := paths[U, (@treesU), S, changed, n]) (coefficient[V, (@treesV)]) (restrict[S, changed])
    (EvaluatedTransport.paste (readCoefficient[V, (@treesV)] n) (readContext[S, changed] n)) X i j h

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
