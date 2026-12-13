import Formal.SHIGURE.Part3.SemanticChanges.RetainedTensorChi
import Formal.SHIGURE.Part3.SemanticChanges.RetainedFamilyDiagram
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTensorRawCoefficientContext

/-! # Ordinary retained tensor comparison in the native nerve -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained

open CategoryTheory TensorRealization NativeCopyingTotalCellReadout
open SHIGURE.ConstrainedChanges.NativeDecoratedTransport

open SHIGURE.ConstrainedChanges
open scoped CategoryTheory.Pseudofunctor.StrongTrans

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

local notation "restrict[" Q "," A "]" =>
  nestedContextRestriction ident inside names (@kept) (@treesU) (@treesV) Q A

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "nextData" => Functor.obj (fixedDataChange b) D
local notation "action[" W "," t "]" => totalCoefficientChange ident W names (@kept) t b D
local notation "forget[" W "," t "," Q "," d "]" => forgetTotal ident W names (@kept) t Q d
local notation "mixed" => nestedContextCoefficientIso ident inside names (@kept) (@treesU) (@treesV) b D

/-- Theorem 7.6. Identify the context edge with the original family component. -/
private theorem context_read (Q : CommAlgCat.{u} k) (d : TensorStructure Q K) :
    restrict[Q,d] ⋙ forget[U, (@treesU), Q, d] =
      forget[V, (@treesV), Q, d] ⋙ (tensorContextJointComparison ident inside).app Q :=
  nestedContextRestriction_forget ident inside names (@kept) (@treesU) (@treesV) Q d

/-- Theorem 7.6. Read the scalar action as the map in the original coefficient family. -/
private theorem action_read :
    action[U, (@treesU)] ⋙ forget[U, (@treesU), S, nextData] =
      forget[U, (@treesU), R, D] ⋙
        ((totalCoefficientFamily (chosenFullCoefficientFamily ident U)).map b.toLoc).toFunctor :=
  total_coefficient_forget ident U names (@kept) (@treesU) b D

/-- Theorem 7.6. The original retained comparison comes from the commuting square. -/
private theorem mixed_transport : isoHomTransport mixed :=
  isoHomTransport_eqToIso (nestedContextCoefficientSquare ident inside names (@kept)
    (@treesU) (@treesV) b D)

/-- Theorem 7.6. Both routes use the actual retained actions and
the original functors that forget the fixed part. -/
def retainedTensorDiagram :
    RetainedFamilyDiagram (tensorContextJointComparison ident inside) b
      (restrict[R, D]) (action[U, (@treesU)]) (action[V, (@treesV)]) (restrict[S, nextData]) mixed where
  source := forget[V, (@treesV), R, D]
  restricted := forget[U, (@treesU), R, D]
  changed := forget[V, (@treesV), S, nextData]
  target := forget[U, (@treesU), S, nextData]
  left := context_read ident names (@kept) inside (@treesU) (@treesV) R D
  bottom := action_read (U := U) ident names (@kept) (@treesU) R D b
  top := action_read (U := V) ident names (@kept) (@treesV) R D b
  right := context_read ident names (@kept) inside (@treesU) (@treesV) S nextData
  retained := mixed_transport ident names (@kept) inside (@treesU) (@treesV) R D b
  native := retainedTensorChi_transport ident inside b

local notation "diagram" =>
  retainedTensorDiagram ident names (@kept) inside (@treesU) (@treesV) R D b

/-- Theorem 7.7. The cell in retainedRawNestedCoefficientChi_paste
reads as the naturality of the original family comparison at all degrees. -/
theorem retainedTensorNerve_readback (n : ℕ) :
    RetainedFamilyDiagram.Reads diagram n :=
  RetainedFamilyDiagram.readback diagram n

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
