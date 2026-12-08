import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveReadback

/-! # Pasting the last two coefficient stages over an already admitted diagram -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization SHIGURE.ConstrainedChanges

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

variable {S T V : CommAlgCat.{u} k}

local notation "family" n:max => originalSupportedNerveFamily A U names R raw n
local notation "readStrict" data:max n:max =>
  strictSupportedNerveRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data n
local notation "stage" data:max f:max =>
  supportedNativeCoefficientChange A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data f
local notation "image" f:max data:max => Functor.obj (admissibleDataChange f) data
local notation "scalar" f:max n:max => originalSupportedNerveScalarMap A U names R raw f n
local notation "readback" data:max f:max n:max =>
  strictSupportedNerveStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw data f n

/-- Compose two actual stages from an already admitted diagram in the original
support family. This transports the native compositor along the strict-stage
readbacks, with source and target both given by actual coefficient images. -/
def strictSupportedNerveStageComposition
    (data : AdmissibleDiagrams S K) (c : S ⟶ T) (d : T ⟶ V) (n : ℕ) :
    changeNerveMap (stage data c) n ⋙
      (changeNerveMap (stage (image c data) d) n ⋙ readStrict (image d (image c data)).obj n) ≅
    changeNerveMap (stage data (c ≫ d)) n ⋙ readStrict (image (c ≫ d) data).obj n := by
  let first := changeNerveMap (stage data c) n
  let source := readStrict data.obj n
  let next := readStrict (image c data).obj n
  exact Functor.isoWhiskerLeft first (readback (image c data) d n) ≪≫
    (Functor.associator first next (scalar d n)).symm ≪≫
    Functor.isoWhiskerRight (readback data c n) (scalar d n) ≪≫
    Functor.associator source (scalar c n) (scalar d n) ≪≫
    Functor.isoWhiskerLeft source
      (Cat.Hom.toNatIso ((family n).mapComp c.toLoc d.toLoc)).symm ≪≫
    (readback data (c ≫ d) n).symm

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
