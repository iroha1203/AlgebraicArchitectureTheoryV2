import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawNerve
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplex

/-! # Ordinal restriction of original specified tensor paths -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
open CategoryTheory Opposite TensorRealization SHIGURE.ConstrainedChanges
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

local notation "Actual" => Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data
local notation "Path" n:max => RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data n
local notation "presentation" n:max =>
  rawPathsEquivalence A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R data n

/-- The evaluated adjacent edge is the original raw H with its two specified
endpoint identifications inserted. -/
theorem rawPathsEquivalence_adjacent (n : ℕ) (path : Path n) (i : Fin n) :
    changeNerveEdge ((presentation n).functor.obj path) i.castSucc i.succ
      (Fin.castSucc_le_succ i) = path.adjacent i := by
  exact changePathsToNerve_adjacent Actual n
    ((changePathsReindex (rawEvaluation A U names (@kept) (@trees)
      (@keptRelations) (@keptPartials) R data) n).obj path) i

/-- The H of the new adjacent edge is the corresponding original long edge,
compared using the endpoint components of the same ordinal restriction. -/
theorem rawPathSimplex_adjacent {m n : SimplexCategory} (θ : m ⟶ n) (path : Path n.len)
    (i : Fin m.len) :
    let restricted := (evaluatedSimplexMap (fun n => presentation n) θ).obj path
    let comparison := (evaluatedSimplexMap_evaluation (fun n => presentation n) θ).hom.app path
    restricted.adjacent i ≫ (comparison.iso.app i.succ).hom =
      (comparison.iso.app i.castSucc).hom ≫
        changeNerveEdge ((presentation n.len).functor.obj path)
          (θ.toOrderHom i.castSucc) (θ.toOrderHom i.succ)
          (θ.toOrderHom.monotone (Fin.castSucc_le_succ i)) := by
  dsimp only
  simpa only [rawPathsEquivalence_adjacent] using
    evaluatedSimplexMap_edge (fun n => presentation n) θ path i.castSucc i.succ
      (Fin.castSucc_le_succ i)

end SHIGURE.SemanticChanges.TensorTheory.Specified.FixedRetained
