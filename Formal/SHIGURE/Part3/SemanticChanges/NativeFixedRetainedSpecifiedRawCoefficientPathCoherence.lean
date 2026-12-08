import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientPathReadback

/-! # Coefficient unit and compositor on evaluated original supported raw paths -/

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

local notation "family" n:max => originalAmbientNerveFamily A U n
local notation "evaluate" n:max =>
  originalRawAmbientNerveEvaluation A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n
local notation "readPath" n:max b:max =>
  supportedRawPathReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n
local notation "readIso" n:max b:max =>
  supportedRawPathReadbackIso A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n

/-- The genuine supported coefficient-unit path transport evaluates to the
original path, by the actual native coefficient unit. -/
def supportedRawPathsUnit (n : ℕ) : readPath n (𝟙 R) ≅ evaluate n :=
  readIso n (𝟙 R) ≪≫
    Functor.isoWhiskerLeft (evaluate n) (Cat.Hom.toNatIso ((family n).mapId ⟨R⟩)) ≪≫
    Functor.rightUnitor (evaluate n)

/-- After the first supported image is read in its native nerve, the next
native coefficient image compares with the direct supported image on all paths. -/
def supportedRawPathsComposition {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) :
    readPath n b ⋙ ((family n).map c.toLoc).toFunctor ≅ readPath n (b ≫ c) :=
  Functor.isoWhiskerRight (readIso n b) (((family n).map c.toLoc).toFunctor) ≪≫
    Functor.associator (evaluate n) (((family n).map b.toLoc).toFunctor)
      (((family n).map c.toLoc).toFunctor) ≪≫
    Functor.isoWhiskerLeft (evaluate n) (Cat.Hom.toNatIso ((family n).mapComp b.toLoc c.toLoc)).symm ≪≫
    (readIso n (b ≫ c)).symm

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
