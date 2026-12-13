import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedSpecifiedSupportedContextLaws
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNerveReadback
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientNestedPaths
import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedForget
import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedChi
import Formal.SHIGURE.Part3.SemanticChanges.RetainedFamilyDiagram

/-! # Reading the specified raw tensor square in the original coefficient family -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization NativeCopyingTotalCellReadout
open SHIGURE.ConstrainedChanges.NativeDecoratedTransport
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) {U V : A.ContextFamily}
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (treesU : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (treesV : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (V.val i)).total (V.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)
  {S T : CommAlgCat.{u} k}

local notation "support[" W "," t "," d "]" =>
  originallyAdmitted A W names (@kept) t (@keptRelations) (@keptPartials) R raw d
local notation "forget[" W "," t "," Q "," d "]" =>
  FixedRetained.forgetTotal A W names (@kept) t (@keptRelations) (@keptPartials) Q d
local notation "supported[" W "," t "," Q "," d "]" =>
  ObjectProperty.ι (support[W, t, d]) ⋙ forget[W, t, Q, d]

variable (a : U ≤ V)

local notation "narrow[" d "]" =>
  originalSupportedNestedContext A a names (@kept) (@treesU) (@treesV) (@keptRelations)
    (@keptPartials) R raw d

variable (b : R ⟶ S)

local notation "targetData" => coefficientImage R b raw
local notation "action[" W "," t "]" =>
  originalSupportedCoefficientChange A W names (@kept) t (@keptRelations) (@keptPartials) R raw b
local notation "mixed" =>
  originalSupportedNestedCoefficient A a names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw b

/-- Theorem 7.6. The fully faithful lift retains equality components. -/
private theorem supported_transport : isoHomTransport mixed := by
  rw [originalSupportedNestedCoefficient_eqToIso]
  exact isoHomTransport_eqToIso _

/-- Theorem 7.6. Read the scalar action as the map in the original coefficient family. -/
private theorem action_read :
    action[U, (@treesU)] ⋙ (supported[U, (@treesU), S, targetData]) =
      forget[U, (@treesU), R, raw] ⋙
        ((totalCoefficientFamily (chosenFullCoefficientFamily A U)).map b.toLoc).toFunctor :=
  supportedCoefficient_forget A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R raw b

/-- Theorem 7.6. The original raw restriction reads before completion. -/
private theorem source_read :
    FixedRetained.nestedContextRestriction A a names (@kept) (@treesU) (@treesV)
        (@keptRelations) (@keptPartials) R raw ⋙ forget[U, (@treesU), R, raw] =
      forget[V, (@treesV), R, raw] ⋙ (specifiedContextJointComparison A a).app R :=
  FixedRetained.nestedContextRestriction_forget A a names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw

/-- Theorem 7.6. The target restriction uses admission from the initial raw diagram. -/
private theorem target_read (d : TensorDomainStructure.Diagrams S K) :
    narrow[d] ⋙ (supported[U, (@treesU), S, d]) =
      (supported[V, (@treesV), S, d]) ⋙ (specifiedContextJointComparison A a).app S :=
  originalSupportedNestedContext_forget A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a d

/-- Theorem 7.6. The first image is restricted by admission
computed before completing the specified diagram. -/
def retainedSpecifiedDiagram :
    RetainedFamilyDiagram (specifiedContextJointComparison A a) b
      (FixedRetained.nestedContextRestriction A a names (@kept) (@treesU) (@treesV)
        (@keptRelations) (@keptPartials) R raw)
      (action[U, (@treesU)]) (action[V, (@treesV)]) (narrow[targetData]) mixed where
  source := forget[V, (@treesV), R, raw]
  restricted := forget[U, (@treesU), R, raw]
  changed := supported[V, (@treesV), S, targetData]
  target := supported[U, (@treesU), S, targetData]
  left := source_read A names (@kept) (@treesU) (@treesV) (@keptRelations) (@keptPartials) R raw a
  bottom := action_read (U := U) A names (@kept) (@treesU)
    (@keptRelations) (@keptPartials) R raw b
  top := action_read (U := V) A names (@kept) (@treesV)
    (@keptRelations) (@keptPartials) R raw b
  right := target_read A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a targetData
  retained := supported_transport A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a b
  native := retainedSpecifiedChi_transport A a b

local notation "diagram" =>
  retainedSpecifiedDiagram A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a b

/-- Theorem 7.7. The square in originalSupportedNestedPaths
reads as the coherent comparison in the original family. -/
theorem retainedSpecifiedNerve_readback (n : ℕ) :
    RetainedFamilyDiagram.Reads diagram n :=
  RetainedFamilyDiagram.readback diagram n

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
