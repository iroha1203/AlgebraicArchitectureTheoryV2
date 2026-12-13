import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawChanges

/-! # Whole independent raw comparisons of specified retained tensor changes -/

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

local notation "Raw" => RawChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "Actual" => Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "semantics" =>
  Functor.toPseudoFunctor' (rows A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data)
local notation "edge" =>
  RawChange.edge A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "arrowEquiv" =>
  rawArrowEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data

/-- The two independent theory isomorphisms and state isomorphisms satisfy the actual theory and state squares. -/
abbrev RawComparison (X Y : Raw) := TotalComparison semantics (edge X) (edge Y)

/-- The actual raw comparison evaluates to the whole isomorphism of changes with its inverse. -/
def rawComparisonChangeHomEquiv (X Y : Raw) :
    RawComparison A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X Y ≃
      ((⟨arrowEquiv X⟩ : ChangeGroupoid Actual) ⟶ ⟨arrowEquiv Y⟩) :=
  totalComparisonChangeHomEquiv semantics (edge X) (edge Y)

/-- Evaluate each raw change at its given theory arrow to induce the groupoid of all comparisons in
Theorem 7.6. -/
private abbrev evaluatedChange (X : Raw) : ChangeGroupoid Actual := ⟨arrowEquiv X⟩

/-- Raw changes carry the groupoid structure of their complete independent comparisons. -/
abbrev RawGroupoid :=
  InducedCategory (ChangeGroupoid Actual)
    (evaluatedChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data)

local notation "RawChanges" => RawGroupoid A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "eval" =>
  evaluatedChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data

/-- Evaluate the independent raw changes and all of their original comparisons. -/
def rawEvaluation : RawChanges ⥤ ChangeGroupoid Actual := inducedFunctor eval

/-- Recover the independent whole comparison from every raw groupoid morphism. -/
def rawComparisonEquiv (X Y : RawChanges) :
    RawComparison A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X Y ≃ (X ⟶ Y) :=
  (rawComparisonChangeHomEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X Y).trans
    (InducedCategory.homEquiv (F := eval) (X := X) (Y := Y)).symm

/-- Evaluation uses the same original comparison in both directions. -/
theorem rawEvaluation_map_rawComparison (X Y : RawChanges)
    (c : RawComparison A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X Y) :
    (rawEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data).map
      (rawComparisonEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X Y c) =
      rawComparisonChangeHomEquiv A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data X Y c :=
  rfl

/-- Evaluation is fully faithful on independent comparisons and recovers every actual arrow. -/
instance : (rawEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data).IsEquivalence where
  faithful := (fullyFaithfulInducedFunctor eval).faithful
  full := (fullyFaithfulInducedFunctor eval).full
  essSurj := Functor.essSurj_of_surj (by
    rintro ⟨X⟩
    refine ⟨(arrowEquiv).symm X, ?_⟩
    exact congrArg Core.mk ((arrowEquiv).apply_symm_apply X))

/-- The retained specified raw changes and their comparisons present the actual whole change groupoid. -/
def rawEquivalence : RawChanges ≌ ChangeGroupoid Actual :=
  (rawEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data).asEquivalence

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
