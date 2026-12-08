import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientAction
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCompletionSupportObjects

/-! # Coefficient images supported by the original raw diagram -/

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

/-- Every original change lands in the supported actual coefficient image.
The full subcategory keeps all native maps between its endpoints. -/
def originalSupportedCoefficientChange {S : CommAlgCat.{u} k} (b : R ⟶ S) :
    FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⥤
      (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R raw (coefficientImage R b raw)).FullSubcategory :=
  (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R raw (coefficientImage R b raw)).lift
    (originalCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) b raw)
    (fun X => FixedRetained.RawLocal.local_admission A U names R raw X.base X.fiber)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
