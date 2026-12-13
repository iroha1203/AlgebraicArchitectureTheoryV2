import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientStageReadback
import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedForget
import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedChi
import Formal.SHIGURE.Part3.SemanticChanges.RetainedFamilyDiagram

/-! # Subsequent specified actions in the same coefficient family -/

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

variable (data : AdmissibleDiagrams S K) (c : S ⟶ T)

local notation "startData" => ObjectProperty.FullSubcategory.obj data
local notation "targetData" => ObjectProperty.FullSubcategory.obj (Functor.obj (admissibleDataChange c) data)
local notation "action[" W "," t "]" =>
  supportedNativeCoefficientChange A W names (@kept) t (@keptRelations) (@keptPartials) R raw data c
local notation "stageSquare" =>
  originalSupportedNestedContext_stage_eq A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a data c

/-- Theorem 7.6. A further scalar action still reads in the original family. -/
private theorem stage_action_read :
    action[U, (@treesU)] ⋙ (supported[U, (@treesU), T, targetData]) =
      (supported[U, (@treesU), S, startData]) ⋙
        ((totalCoefficientFamily (chosenFullCoefficientFamily A U)).map c.toLoc).toFunctor :=
  supportedNativeCoefficient_forget A U names (@kept) (@treesU) (@keptRelations) (@keptPartials) R raw data c

/-- Theorem 7.6. At later stages the restriction uses the same context comparison. -/
private theorem stage_context_read (d : TensorDomainStructure.Diagrams S K) :
    narrow[d] ⋙ (supported[U, (@treesU), S, d]) =
      (supported[V, (@treesV), S, d]) ⋙ (specifiedContextJointComparison A a).app S :=
  originalSupportedNestedContext_forget A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a d

/-- Theorem 7.6. At a further stage, admission is still defined by the
starting raw diagram, while both actions use the current admissible datum. -/
def retainedStageDiagram :
    RetainedFamilyDiagram (specifiedContextJointComparison A a) c
      (narrow[startData]) (action[U, (@treesU)]) (action[V, (@treesV)]) (narrow[targetData])
      (eqToIso stageSquare) where
  source := supported[V, (@treesV), S, startData]
  restricted := supported[U, (@treesU), S, startData]
  changed := supported[V, (@treesV), T, targetData]
  target := supported[U, (@treesU), T, targetData]
  left := stage_context_read A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a startData
  bottom := stage_action_read (U := U) A names (@kept) (@treesU)
    (@keptRelations) (@keptPartials) R raw data c
  top := stage_action_read (U := V) A names (@kept) (@treesV)
    (@keptRelations) (@keptPartials) R raw data c
  right := stage_context_read A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a targetData
  retained := isoHomTransport_eqToIso stageSquare
  native := retainedSpecifiedChi_transport A a c

local notation "diagram" =>
  retainedStageDiagram A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a data c

/-- Theorem 7.7. The subsequent square reads as the next naturality cell
of the same comparison on the original nerve. -/
theorem retainedStageNerve_readback (n : ℕ) :
    RetainedFamilyDiagram.Reads diagram n :=
  RetainedFamilyDiagram.readback diagram n

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
