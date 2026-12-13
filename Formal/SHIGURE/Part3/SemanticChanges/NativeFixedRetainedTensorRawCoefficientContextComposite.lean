import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext

/-! # The actual proper retained mixed comparison on every original composite -/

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

local notation "evaluation[" U "," trees "," Q "," data "]" =>
  retainedRawPathsEquivalence ident names (@kept) U trees Q data
/-- For the composite edge in Theorem 7.7, use the scalar image of the shared structure as the
common datum of both supported routes. -/
private abbrev changedData := (fixedDataChange b).obj D

local notation "sourceTotal" => Total ident V names (@kept) (@treesV) R D
local notation "targetTotal" => Total ident U names (@kept) (@treesU) S (changedData R D b)

local notation "actualChi" =>
  nestedContextCoefficientIso ident inside names (@kept) (@treesU) (@treesV) b D

/-- The native χ commutes with every original composite of the same raw path. -/
theorem retainedRawNestedCoefficient_composite {n : ℕ}
    (X : retainedRawPaths ident names (@kept) V (@treesV) R D n)
    (i j : Fin (n + 1)) (h : i ≤ j) :
    type_of% (changeNerveMapIso_edge (C := sourceTotal) (D := targetTotal) actualChi
      ((evaluation[V, (@treesV), R, D] n).functor.obj X) i j h) :=
  changeNerveMapIso_edge (C := sourceTotal) (D := targetTotal) actualChi ((evaluation[V, (@treesV), R, D] n).functor.obj X) i j h

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
