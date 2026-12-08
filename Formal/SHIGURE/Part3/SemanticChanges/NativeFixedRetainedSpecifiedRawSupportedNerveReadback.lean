import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveCoherence


/-! # Read original supported scalar stages in the coherent supported coefficient family -/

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

local notation "P" S:max n:max => originalSupportedNerveAt A U names R raw S n
local notation "family" n:max => originalSupportedNerveFamily A U names R raw n
local notation "strictRead" data:max n:max =>
  strictSupportedNerveRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data n

/-- The first actual supported stage agrees with the scalar map of the
same coherent support family. -/
def supportedRawOneStageReadback {S : CommAlgCat.{u} k} (b : R ⟶ S) (n : ℕ) :
    supportedRawOneStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n ≅
      supportedRawSourceRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n ⋙
        ((family n).map b.toLoc).toFunctor :=
  ((P S n).fullyFaithfulι.whiskeringRight _).preimageIso
    (supportedRawPathReadbackIso A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n)

/-- The next actual strict stage is the native scalar map in the same
supported family, with no change in the original datum used for support. -/
def strictSupportedNerveStageReadback {S T : CommAlgCat.{u} k}
    (data : AdmissibleDiagrams S K) (c : S ⟶ T) (n : ℕ) :
    changeNerveMap
        (supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials)
          R raw data c) n ⋙ strictRead ((admissibleDataChange c).obj data).obj n ≅
      strictRead data.obj n ⋙ ((family n).map c.toLoc).toFunctor :=
  ((P T n).fullyFaithfulι.whiskeringRight _).preimageIso
    (supportedNativeCoefficientNerve_readback A U names (@kept) (@trees) (@keptRelations)
      (@keptPartials) R raw data c n ≪≫
      Functor.isoWhiskerLeft
        (strictRead data.obj n ⋙ (P S n).ι) (eqToIso (originalAmbientNerveFamily_map A U S n c).symm))

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
