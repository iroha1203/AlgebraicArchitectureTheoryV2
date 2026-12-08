import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionRows

/-! # Recover the original objects from the supported raw completion -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory Opposite TensorRealization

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

section Support

variable {S : CommAlgCat.{u} k} (target : TensorDomainStructure.Diagrams S K)

/-- The original fixed datum must admit coefficient extension at the object's
theory index. This property is taken from the original scalar ring and diagram. -/
def originallyAdmitted : ObjectProperty
    (FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) S target) :=
  fun X =>
    (RetainedPointwise.Specified.retainedData (K := RawShared.presentation (k := k) K)
      (names X.base) (U.val X.base) R raw).AdmitsBaseChange

end Support

/-- At the original coefficient ring, every object in the supported completion
has exactly its original fixed datum. -/
private def recoverObject
    (X : (originallyAdmitted A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw (complete R raw).obj).FullSubcategory) :
    FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw :=
  ⟨X.obj.base, ⟨X.obj.fiber.val,
    X.obj.fiber.property.trans (pullback_complete R _ raw X.property)⟩⟩

/-- Every supported completed object is precisely the image of an original
fixed model in the same theory, with its full original carrier data. -/
theorem originalCompletedObject_surjective
    (Y : (originallyAdmitted A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw (complete R raw).obj).FullSubcategory) :
    ∃ X, (originalToCompletedTotal A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw).obj X = Y.obj := by
  rcases Y with ⟨⟨i, Y⟩, admitted⟩
  let X := recoverObject A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R raw ⟨⟨i, Y⟩, admitted⟩
  refine ⟨X, ?_⟩
  have row : (originalToCompletedAt A U names R raw i).obj X.fiber = Y :=
    Subtype.ext rfl
  exact congrArg (fun state : FixedRetained.Models A U names R (complete R raw).obj i =>
    (⟨i, state⟩ : FixedRetained.Total A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R (complete R raw).obj)) row

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
