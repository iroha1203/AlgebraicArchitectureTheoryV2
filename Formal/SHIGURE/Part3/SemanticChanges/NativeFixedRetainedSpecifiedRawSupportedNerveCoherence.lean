import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveActions
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawCoefficientPathStages

/-! # Units and compositors in the common original supported native nerve -/

universe u j h x

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion

open CategoryTheory CategoryTheory.Bicategory Opposite TensorRealization SHIGURE.ConstrainedChanges

/-- Full faithfulness of the support inclusion recovers the given ambient isomorphism after lifting
the coherence maps of Theorem 7.7. -/
private theorem support_iso_read {C D : Type*} [Category C] [Category D]
    (P : ObjectProperty D) {L M : C ⥤ P.FullSubcategory} (e : L ⋙ P.ι ≅ M ⋙ P.ι) :
    Functor.isoWhiskerRight ((P.fullyFaithfulι.whiskeringRight C).preimageIso e) P.ι = e :=
  Iso.ext ((P.fullyFaithfulι.whiskeringRight C).map_preimage e.hom)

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

/-- The inherited native scalar unit lives in the original supported source
nerve, with both actual paths and all comparisons retained. -/
def supportedRawNerveUnit (n : ℕ) :
    supportedRawOneStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw (𝟙 R) n ≅
      supportedRawSourceRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n :=
  ((P R n).fullyFaithfulι.whiskeringRight _).preimageIso
    (supportedRawPathsUnit A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n)

/-- Iterated and direct coefficient images compare as actual supported paths
in the common target with the same original admission criterion. -/
def supportedRawNerveComposition {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) :
    supportedRawTwoStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n ≅
      supportedRawOneStageRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw (b ≫ c) n :=
  ((P T n).fullyFaithfulι.whiskeringRight _).preimageIso
    (twoSupportedRawPathStages_comp A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n)

/-- The supported unit retains the entire native path comparison. -/
theorem supportedRawNerveUnit_native (n : ℕ) :
    Functor.isoWhiskerRight
      (supportedRawNerveUnit A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n)
      (P R n).ι =
    supportedRawPathsUnit A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n :=
  support_iso_read _ _

/-- Forgetting support reads the entire native compositor of the actual stages. -/
theorem supportedRawNerveComposition_native {S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) (n : ℕ) :
    Functor.isoWhiskerRight
      (supportedRawNerveComposition A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n)
      (P T n).ι =
    twoSupportedRawPathStages_comp A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw b c n :=
  support_iso_read _ _

local notation "family" n:max => originalSupportedNerveFamily A U names R raw n
local notation "evaluate" n:max =>
  supportedRawSourceRead A U names (@kept) (@trees) (@keptRelations) (@keptPartials) R raw n

/-- Both pastings of the actual coefficient tower agree on every original raw
path in the common supported native nerve, with the original scalar associator. -/
theorem supportedRawNerveAssociativity {S T V : CommAlgCat.{u} k}
    (b : R ⟶ S) (c : S ⟶ T) (d : T ⟶ V) (n : ℕ) :
    Functor.whiskerLeft (evaluate n)
      (((family n).mapComp b.toLoc c.toLoc).inv ▷ (family n).map d.toLoc ≫
        ((family n).mapComp (b.toLoc ≫ c.toLoc) d.toLoc).inv).toNatTrans =
    Functor.whiskerLeft (evaluate n)
      ((α_ ((family n).map b.toLoc) ((family n).map c.toLoc) ((family n).map d.toLoc)).hom ≫
        (family n).map b.toLoc ◁ ((family n).mapComp c.toLoc d.toLoc).inv ≫
        ((family n).mapComp b.toLoc (c.toLoc ≫ d.toLoc)).inv ≫
        (family n).map₂ (α_ b.toLoc c.toLoc d.toLoc).inv).toNatTrans :=
  congrArg (fun η => Functor.whiskerLeft (evaluate n) η.toNatTrans)
    ((family n).mapComp_assoc_left_inv b.toLoc c.toLoc d.toLoc)

end SHIGURE.SemanticChanges.TensorTheory.Specified.RawCompletion
