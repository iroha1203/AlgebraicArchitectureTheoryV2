import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientReduct
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveActions

/-! # The full objects at the vertices of actual coefficient paths -/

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

local notation "Paths" n:max =>
  FixedRetained.RawPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n
local notation "image" b:max n:max =>
  supportedCoefficientPaths A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n
local notation "stage" data:max c:max =>
  supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data c
local notation "strict" data:max =>
  originallyAdmitted A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data
local notation "original" =>
  FixedRetained.Total A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw

/-- Every vertex of the actual transported path is acted on by the owning
coefficient functor before any fixed datum or model is projected. -/
theorem supportedPathVertex_obj {S : CommAlgCat.{u} k} (b : R ⟶ S)
    (n : ℕ) (x : Paths n) (v : Fin (n + 1)) :
    (((image b n).obj x).vertex v).of =
      (originalSupportedCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b).obj
        (x.vertex v).of := rfl

/-- The object of the first image keeps the original theory index and the
whole local coefficient object. -/
theorem originalSupportedCoefficient_obj {S : CommAlgCat.{u} k} (b : R ⟶ S) (X : original) :
    ((originalSupportedCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b).obj
        X).obj =
      ⟨X.base, (originalCoefficientAt A U names R raw X.base b).obj X.fiber⟩ := rfl

/-- The object of the next stage keeps its inherited theory index and uses
the whole native local model action over the earlier admitted image. -/
theorem supportedNativeCoefficient_obj {S T : CommAlgCat.{u} k}
    (data : AdmissibleDiagrams S K) (c : S ⟶ T) (X : (strict data.obj).FullSubcategory) :
    ((stage data c).obj X).obj =
      ⟨X.obj.base, (FixedRetained.nativeCoefficientAt A U names S data c X.obj.base).obj X.obj.fiber⟩ := rfl

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
