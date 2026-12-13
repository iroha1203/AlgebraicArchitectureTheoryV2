import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawStates

/-! # Whole raw changes of the retained specified tensor total -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization
universe x

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  (A : ChosenContextInterpretations.{u,j,h,x} k J) (U : A.ContextFamily)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), TensorTheory.ComparisonWitness
    ((A.rep f).comp (RawShared.inclusion (names i))).program (RawShared.inclusion (names l)).program)
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.Specified.RawPullbacks.rawContext (names i) (U.val i)).total (U.val l).total)
  (keptRelations : ∀ {i l : J} (f : i ⟶ l) r,
    (A.rep f).relation ((names i).val.onRel r) = (names l).val.onRel r)
  (keptPartials : ∀ {i l : J} (f : i ⟶ l) p,
    (A.rep f).partialOp ((names i).val.onPartial p) = (names l).val.onPartial p)
  (R : CommAlgCat.{u} k) (data : TensorDomainStructure.Diagrams R K)

/-- The two independent endpoints, the original translation, and its primitive fixed state. -/
structure RawChange where
  source : J
  target : J
  translation : source ⟶ target
  sourceModel : Models A U names R data source
  targetModel : Models A U names R data target
  state : RawState A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
    translation sourceModel targetModel

local notation "Raw" => RawChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "Actual" => Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "stateEquivalence" =>
  rawStateEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data

/-- The independent source of the change is the same actual fixed total model. -/
def RawChange.sourceTotal (X : Raw) : Actual := ⟨X.source, X.sourceModel⟩

/-- The independent target of the change is the same actual fixed total model. -/
def RawChange.targetTotal (X : Raw) : Actual := ⟨X.target, X.targetModel⟩

/-- Evaluate the original translation and the complete fixed primitive state. -/
def RawChange.edge (X : Raw) :
    RawChange.sourceTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X ⟶
      RawChange.targetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X :=
  ⟨X.translation, stateEquivalence X.translation X.sourceModel X.targetModel X.state⟩

/-- Evaluating the original data gives an arrow of the actual fixed total. -/
def RawChange.toArrow (X : Raw) : Arrow Actual :=
  Arrow.mk (RawChange.edge A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X)

/-- Recover both fixed endpoints and all independent linear maps from an arbitrary actual change. -/
def RawChange.ofArrow (X : Arrow Actual) : Raw :=
  ⟨X.left.base, X.right.base, X.hom.base, X.left.fiber, X.right.fiber,
    (stateEquivalence X.hom.base X.left.fiber X.right.fiber).symm X.hom.fiber⟩

local notation "toArrow" =>
  RawChange.toArrow A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "ofArrow" =>
  RawChange.ofArrow A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data

/-- Apply the state equivalence at the original endpoints to recover the raw change after evaluation
in Theorem 7.6. -/
private theorem rawChange_left_inv (X : Raw) : ofArrow (toArrow X) = X := by
  rcases X with ⟨i, l, f, M, N, H⟩
  change RawChange.mk i l f M N ((stateEquivalence f M N).symm (stateEquivalence f M N H)) = _
  rw [Equiv.symm_apply_apply]

/-- Use the inverse state correspondence at the given theory arrow to recover every total arrow from
its presentation in Theorem 7.6. -/
private theorem rawChange_right_inv (X : Arrow Actual) : toArrow (ofArrow X) = X := by
  rcases X with ⟨⟨i, M⟩, ⟨l, N⟩, ⟨f, H⟩⟩
  change Arrow.mk (T := Actual) (show (⟨i, M⟩ : Actual) ⟶ ⟨l, N⟩ from
    ⟨f, stateEquivalence f M N ((stateEquivalence f M N).symm H)⟩) = _
  simp only [Equiv.apply_symm_apply]
  rfl

/-- Every actual change has exactly its independent original primitive data. -/
def rawArrowEquiv : Raw ≃ Arrow Actual where
  toFun := toArrow
  invFun := ofArrow
  left_inv := rawChange_left_inv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
  right_inv := rawChange_right_inv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
