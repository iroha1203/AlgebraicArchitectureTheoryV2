import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveReadback
import Formal.SHIGURE.Part3.SemanticChanges.EvaluatedCoefficientUnits

/-! # Theorem 7.7. Both unit laws with original support for specified Tensor

## Implementation notes

Support is computed at the original diagram. The actual two stages may
live over a different fixed datum from the direct image. Both are read
in the same full subcategory before applying the native unit laws.
-/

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
open EvaluatedTransport CategoryTheory.Bicategory

variable {S : CommAlgCat.{u} k} (b : R ⟶ S)

local notation "family" n:max => originalSupportedNerveFamily A U names R raw n
local notation "one" f:max n:max => supportedRawOneStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f n
local notation "two" f:max g:max n:max =>
  supportedRawSecondStageReadback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f g n
local notation "compare" f:max g:max n:max =>
  supportedRawNerveComposition A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw f g n
local notation "evaluate" n:max => supportedRawSourceRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n
local notation "source" n:max => supportedRawNerveUnit A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n

/-- The supported unit uses the same original comparison as the one-stage readout. -/
theorem supportedUnit_readback (n : ℕ) :
    source n = readUnit (family n) (a := ⟨R⟩) (E := evaluate n) (one (𝟙 R) n) := by
  apply Iso.ext
  apply NatTrans.ext
  funext p
  apply ObjectProperty.hom_ext
  rfl

/-- The first identity stage cancels by the supported source unit. -/
theorem supportedTower_left (n : ℕ) :
    compare (𝟙 R) b n =
      two (𝟙 R) b n ≪≫ Functor.isoWhiskerRight (source n)
        (originalSupportedNerveScalarMap A U names R raw b n) ≪≫
        Functor.isoWhiskerLeft (evaluate n)
          (Cat.Hom.toNatIso ((family n).map₂Iso (λ_ b.toLoc))).symm ≪≫
        (one (𝟙 R ≫ b) n).symm := by
  refine (supportedRawNerveComposition_readback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw
    (𝟙 R) b n).trans ?_
  exact readTower_left (family n) b.toLoc (E := evaluate n)
    (one (𝟙 R) n) (two (𝟙 R) b n) (one (𝟙 R ≫ b) n)
    (supportedUnit_readback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n)

/-- The second identity stage acts on the actual supported first image. -/
theorem supportedTower_right (n : ℕ) :
    compare b (𝟙 S) n =
      readUnit (family n) (a := ⟨S⟩)
        (E := supportedRawOneStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b n)
        (two b (𝟙 S) n) ≪≫ one b n ≪≫ Functor.isoWhiskerLeft (evaluate n)
          (Cat.Hom.toNatIso ((family n).map₂Iso (ρ_ b.toLoc))).symm ≪≫
        (one (b ≫ 𝟙 S) n).symm := by
  refine (supportedRawNerveComposition_readback A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b (𝟙 S) n).trans ?_
  exact readTower_right (family n) b.toLoc (E := evaluate n)
    (one b n) (two b (𝟙 S) n) (one (b ≫ 𝟙 S) n)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
