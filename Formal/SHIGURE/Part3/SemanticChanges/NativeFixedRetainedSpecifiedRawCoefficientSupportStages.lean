import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientSupport

/-! # Subsequent coefficient images supported by the original raw diagram -/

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

/-- Further coefficient extension acts on every model over the already admitted
image and carries forward the support of the original raw diagram. -/
def supportedNativeCoefficientChange {S T : CommAlgCat.{u} k}
    (data : AdmissibleDiagrams S K) (c : S ⟶ T) :
    (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
      R raw data.obj).FullSubcategory ⥤
      (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        R raw ((admissibleDataChange c).obj data).obj).FullSubcategory :=
  (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R raw ((admissibleDataChange c).obj data).obj).lift
    ((originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data.obj).ι ⋙
      FixedRetained.nativeTotalCoefficientChange A U names (@kept) (@trees) (@keptRelations)
        (@keptPartials) S data c)
    (fun X => X.property)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
