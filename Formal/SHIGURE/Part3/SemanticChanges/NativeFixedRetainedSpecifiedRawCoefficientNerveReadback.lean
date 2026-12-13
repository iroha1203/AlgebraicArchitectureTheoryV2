import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientSupport
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientForget
import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveTransport

/-! # Native reading of all supported coefficient chains -/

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

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "action" =>
  originalSupportedCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b

/-- Forget the prescribed raw reduct to read the original chain in the ambient nerve before scalar
extension in Theorem 7.7. -/
private abbrev originalInclusion :=
  FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw

/-- Include the originally supported image and forget its new fixed datum to read the transported
chain in the ambient nerve of Theorem 7.7. -/
private abbrev supportedInclusion :=
  (originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
    R raw (coefficientImage R b raw)).ι ⋙
      FixedRetained.forgetTotal A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
        S (coefficientImage R b raw)

/-- The supported coefficient image, read in the actual chosen ambient total,
is the native coefficient image of the original whole fixed model or arrow. -/
theorem supportedCoefficient_forget :
    action ⋙ supportedInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b =
      originalInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw ⋙
        Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b :=
  originalCoefficientChange_forget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b

/-- The whole native coefficient image reads identically on all vertices,
all original edges and all comparisons of any supported finite chain. -/
def supportedCoefficientNerve_readback (n : ℕ) :
    changeNerveMap action n ⋙ changeNerveMap
        (supportedInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b) n ≅
      changeNerveMap
        (originalInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw) n ⋙
          changeNerveMap (Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b) n := by
  let original := originalInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
  let supported := supportedInclusion A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b
  let ambient := Specified.mixedTotalCoefficientChange (restrictedTheoryFunctor A U) b
  have square : action ⋙ supported = original ⋙ ambient :=
    supportedCoefficient_forget A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b
  exact (changeNerveMapComp action supported n).symm ≪≫
    changeNerveMapIso (eqToIso square) n ≪≫ changeNerveMapComp original ambient n

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
