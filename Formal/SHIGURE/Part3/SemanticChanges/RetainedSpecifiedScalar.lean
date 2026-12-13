import Formal.SHIGURE.Part3.SemanticChanges.RetainedSpecifiedNerve
import Formal.SHIGURE.Part3.SemanticChanges.RetainedStageNerve
import Formal.SHIGURE.Part3.SemanticChanges.RetainedScalarLaws

/-! # Scalar unit and tower with the original specified support -/

universe u j h x

noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory TensorRealization RetainedFamilyDiagram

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

variable (a : U ≤ V) (b : R ⟶ S) (c : S ⟶ T)
  {n : ℕ} (X : ChangeNerveGroupoid (FixedRetained.Total A V names (@kept) (@treesV)
    (@keptRelations) (@keptPartials) R raw) n)

local notation "initial[" f "]" =>
  retainedSpecifiedDiagram A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a f
local notation "secondStage" =>
  retainedStageDiagram A names (@kept) (@treesU) (@treesV)
    (@keptRelations) (@keptPartials) R raw a (Functor.obj (admissibleDataChange b) (complete R raw)) c

/-- Theorem 7.6. Even the identity action reads on the original
support through the native coefficient unit. -/
theorem retainedSpecified_scalarUnit :
    ScalarUnit (initial[𝟙 R]) X :=
  RetainedFamilyDiagram.scalarUnit (initial[𝟙 R]) X

/-- Theorem 7.7. Read the second interchange at the admitted first
image while keeping the support of the original, possibly uncompleted datum. -/
theorem retainedSpecified_scalarTower :
    ScalarTower (initial[b]) secondStage (initial[b ≫ c]) rfl rfl X :=
  RetainedFamilyDiagram.scalarTower (initial[b]) secondStage (initial[b ≫ c]) rfl rfl X

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
