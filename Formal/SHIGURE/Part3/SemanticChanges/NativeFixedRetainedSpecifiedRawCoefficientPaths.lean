import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientSupport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawNerve
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveWitnessTransport

/-! # All-degree coefficient transport of original supported specified paths -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges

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
  (R : CommAlgCat.{u} k) (raw : TensorDomainStructure.Diagrams R K)

/-- Evaluate edge witnesses and apply the given semantic functor to obtain a path with both endpoint
identifications in Theorem 7.7. -/
private def witnessedPathMap {C D E : Type*} [Category C] [Category D] [Groupoid E]
    (Eval : E ⥤ ChangeGroupoid C) (F : C ⥤ D) (n : ℕ) :
    GeneralChangePath Eval n ⥤ ChangeNervePaths D n :=
  generalPathMap Eval (𝟭 (ChangeGroupoid D)) F (Eval ⋙ mapChanges F)
    (Functor.rightUnitor (Eval ⋙ mapChanges F)) n

/-- Use naturality of witnessed path transport to compute each new successor arrow from the original
one in Theorem 7.7. -/
private theorem witnessedPathMap_adjacent {C D E : Type*} [Category C] [Category D] [Groupoid E]
    (Eval : E ⥤ ChangeGroupoid C) (F : C ⥤ D) (n : ℕ)
    (path : GeneralChangePath Eval n) (i : Fin n) :
    ((witnessedPathMap Eval F n).obj path).adjacent i = F.map (path.adjacent i) :=
  generalPathMap_adjacent Eval (𝟭 (ChangeGroupoid D)) F (Eval ⋙ mapChanges F)
    (Functor.rightUnitor (Eval ⋙ mapChanges F)) path i

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "Actual" =>
  FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
local notation "Target" =>
  ObjectProperty.FullSubcategory (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R raw (coefficientImage R b raw))
local notation "action" =>
  originalSupportedCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b
local notation "eval" =>
  FixedRetained.rawEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw

/-- The actual supported coefficient functor transports the complete change groupoid. -/
def supportedCoefficientChanges : ChangeGroupoid Actual ⥤ ChangeGroupoid Target :=
  mapChanges action

/-- Each coefficient path has the actual supported image vertices, edges,
both endpoint identifications, and their comparisons in every finite degree. -/
def supportedCoefficientPaths (n : ℕ) :
    FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⥤
      ChangeNervePaths Target n :=
  witnessedPathMap eval action n

/-- Inserting the transported endpoint identifications gives exactly the
native coefficient image of each original adjacent H. -/
theorem supportedCoefficientPaths_adjacent (n : ℕ)
    (path : FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n)
    (i : Fin n) :
    ((supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n).obj
      path).adjacent i = (action).map (path.adjacent i) :=
  witnessedPathMap_adjacent eval action n path i

/-- Evaluating either route gives the same supported native coefficient chain,
with the whole path comparison in every degree. -/
def supportedCoefficientPaths_evaluation (n : ℕ) :
    supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ⋙
        changePathsToNerve Target n ≅
      (FixedRetained.rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations)
        (@keptPartials) R raw n).functor ⋙ changeNerveMap action n := by
  rw [FixedRetained.rawPathsEquivalence_functor A U names (@kept) (@trees) (@keptRelations)
    (@keptPartials) R raw n]
  exact generalPathToChangeNerveNaturality eval (𝟭 (ChangeGroupoid Target)) action
    (eval ⋙ supportedCoefficientChanges A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b)
    (Functor.rightUnitor (eval ⋙ mapChanges action)) n

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
