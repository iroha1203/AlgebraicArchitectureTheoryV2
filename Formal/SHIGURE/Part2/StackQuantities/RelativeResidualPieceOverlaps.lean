import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourcePullback
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourceComparisons
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceBaseGeometry

/-! # Original residual source comparisons on the actual common-cover pairs

Both full pulled-back sources are compared through the same original
structural point and the derived locally constant change of splitting.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualTransport ResidualPieceBaseGeometry
universe u

/-- The common-overlap source comparison preserves its inclusion after both endpoint frame
changes. -/
private theorem iso_middle_inclusion {K : Type*} [Category* K]
    {A B A' B' C : K} (a : A ≅ A') (b : B ≅ B') (e : A' ≅ B')
    (i : A' ⟶ C) (j : B' ⟶ C) (he : e.hom ≫ j = i) :
    (a ≪≫ e ≪≫ b.symm).hom ≫ (b.hom ≫ j) = a.hom ≫ i := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rewrite [he]
  rfl

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The first pulled original inclusion is read in the actual symmetric
algebra on the genuine overlap test. -/
def commonOverlapLeftInclusion (i j : atlas.cover.I₀) :
    (Scheme.Modules.pullback (pullback.fst (atlas.cover.f i) (atlas.cover.f j))).obj
      (commonPieceSource P valid atlas hA i).obj ⟶
    algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra
      ((P.quantitySheaf valid atlas hA).module (overlapTest atlas.point atlas.cover i j))) := by
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let Ty : CoGrothendieck F := overlapTest atlas.point atlas.cover i j
  let gi : Ty ⟶ Ti := overlapLeft atlas.point atlas.cover i j
  let ci : CommonSplittingChart B Ti := atlas.splitting i
  let di : CommonLawSplittingChart P Ti ci := atlas.lawSplitting i
  change (Scheme.Modules.pullback gi.base).obj (chartSource P valid atlas hA Ti ci di) ⟶
    algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module Ty))
  exact (Scheme.Modules.pullback gi.base).map (chartInclusion P valid atlas hA Ti ci di) ≫
    (chartAmbientPullbackIso P valid atlas hA gi).hom

/-- The second pulled original inclusion is read in the same actual
overlap symmetric algebra, with its original structural transition. -/
def commonOverlapRightInclusion (i j : atlas.cover.I₀) :
    (Scheme.Modules.pullback (pullback.snd (atlas.cover.f i) (atlas.cover.f j))).obj
      (commonPieceSource P valid atlas hA j).obj ⟶
    algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra
      ((P.quantitySheaf valid atlas hA).module (overlapTest atlas.point atlas.cover i j))) := by
  let Tj : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f j)
  let Ty : CoGrothendieck F := overlapTest atlas.point atlas.cover i j
  let gj : Ty ⟶ Tj := overlapRight atlas.point atlas.cover i j
  let cj : CommonSplittingChart B Tj := atlas.splitting j
  let dj : CommonLawSplittingChart P Tj cj := atlas.lawSplitting j
  change (Scheme.Modules.pullback gj.base).obj (chartSource P valid atlas hA Tj cj dj) ⟶
    algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra ((P.quantitySheaf valid atlas hA).module Ty))
  exact (Scheme.Modules.pullback gj.base).map (chartInclusion P valid atlas hA Tj cj dj) ≫
    (chartAmbientPullbackIso P valid atlas hA gj).hom

/-- The original flat pair projections and actual locally constant
change of splitting construct an isomorphism of full residual sources. -/
def commonOverlapSourceIso (i j : atlas.cover.I₀) :
    (Scheme.Modules.pullback (pullback.fst (atlas.cover.f i) (atlas.cover.f j))).obj
      (commonPieceSource P valid atlas hA i).obj ≅
    (Scheme.Modules.pullback (pullback.snd (atlas.cover.f i) (atlas.cover.f j))).obj
      (commonPieceSource P valid atlas hA j).obj := by
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let Tj : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f j)
  let Ty : CoGrothendieck F := overlapTest atlas.point atlas.cover i j
  let gi : Ty ⟶ Ti := overlapLeft atlas.point atlas.cover i j
  let gj : Ty ⟶ Tj := overlapRight atlas.point atlas.cover i j
  let ci : CommonSplittingChart B Ti := atlas.splitting i
  let cj : CommonSplittingChart B Tj := atlas.splitting j
  let di : CommonLawSplittingChart P Ti ci := atlas.lawSplitting i
  let dj : CommonLawSplittingChart P Tj cj := atlas.lawSplitting j
  letI : Flat (atlas.cover.f i) := (atlas.cover.map_prop i).1
  letI : Flat (atlas.cover.f j) := (atlas.cover.map_prop j).1
  haveI : Flat gi.base := by
    change Flat (pullback.fst (atlas.cover.f i) (atlas.cover.f j))
    infer_instance
  haveI : Flat gj.base := by
    change Flat (pullback.snd (atlas.cover.f i) (atlas.cover.f j))
    infer_instance
  let ci' := pullbackCommonChart valid.1 gi ci
  let cj' := pullbackCommonChart valid.1 gj cj
  let di' := pullbackCommonLawChart P valid.1 gi ci di
  let dj' := pullbackCommonLawChart P valid.1 gj cj dj
  have hci : ci'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gi ci (hA.2.2.2.1 i)
  have hcj : cj'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gj cj (hA.2.2.2.1 j)
  have hdi : di'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gi ci di (hA.2.2.2.2 i)
  have hdj : dj'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gj cj dj (hA.2.2.2.2 j)
  let a := chartSourcePullbackIso P valid atlas hA gi ci di
  let b := chartSourcePullbackIso P valid atlas hA gj cj dj
  let e := chartSourceSplittingIso P valid atlas hA Ty ci' cj' di' dj' hci hcj hdi hdj
  change (Scheme.Modules.pullback gi.base).obj (chartSource P valid atlas hA Ti ci di) ≅
    (Scheme.Modules.pullback gj.base).obj (chartSource P valid atlas hA Tj cj dj)
  exact a ≪≫ e ≪≫ b.symm

/-- The constructed actual overlap isomorphism preserves the original
inclusions into the common native symmetric algebra. -/
theorem commonOverlapSourceIso_inclusion (i j : atlas.cover.I₀) :
    (commonOverlapSourceIso P valid atlas hA i j).hom ≫
      commonOverlapRightInclusion P valid atlas hA i j =
    commonOverlapLeftInclusion P valid atlas hA i j := by
  let Ti : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let Tj : CoGrothendieck F := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f j)
  let Ty : CoGrothendieck F := overlapTest atlas.point atlas.cover i j
  let gi : Ty ⟶ Ti := overlapLeft atlas.point atlas.cover i j
  let gj : Ty ⟶ Tj := overlapRight atlas.point atlas.cover i j
  let ci : CommonSplittingChart B Ti := atlas.splitting i
  let cj : CommonSplittingChart B Tj := atlas.splitting j
  let di : CommonLawSplittingChart P Ti ci := atlas.lawSplitting i
  let dj : CommonLawSplittingChart P Tj cj := atlas.lawSplitting j
  letI : Flat (atlas.cover.f i) := (atlas.cover.map_prop i).1
  letI : Flat (atlas.cover.f j) := (atlas.cover.map_prop j).1
  haveI : Flat gi.base := by
    change Flat (pullback.fst (atlas.cover.f i) (atlas.cover.f j))
    infer_instance
  haveI : Flat gj.base := by
    change Flat (pullback.snd (atlas.cover.f i) (atlas.cover.f j))
    infer_instance
  let ci' := pullbackCommonChart valid.1 gi ci
  let cj' := pullbackCommonChart valid.1 gj cj
  let di' := pullbackCommonLawChart P valid.1 gi ci di
  let dj' := pullbackCommonLawChart P valid.1 gj cj dj
  have hci : ci'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gi ci (hA.2.2.2.1 i)
  have hcj : cj'.PreservesOperations := pullbackCommonChart_preservesOperations valid.1
    valid.2.2.1 gj cj (hA.2.2.2.1 j)
  have hdi : di'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gi ci di (hA.2.2.2.2 i)
  have hdj : dj'.PreservesInputs := pullbackCommonLawChart_preservesInputs P valid.1
    valid.2.2.2.2.2 gj cj dj (hA.2.2.2.2 j)
  let a := chartSourcePullbackIso P valid atlas hA gi ci di
  let b := chartSourcePullbackIso P valid atlas hA gj cj dj
  let e := chartSourceSplittingIso P valid atlas hA Ty ci' cj' di' dj' hci hcj hdi hdj
  let ni := chartInclusion P valid atlas hA Ty ci' di'
  let nj := chartInclusion P valid atlas hA Ty cj' dj'
  have ha : a.hom ≫ ni = commonOverlapLeftInclusion P valid atlas hA i j :=
    chartSourcePullbackMap_inclusion P valid atlas hA gi ci di
  have hb : b.hom ≫ nj = commonOverlapRightInclusion P valid atlas hA i j :=
    chartSourcePullbackMap_inclusion P valid atlas hA gj cj dj
  have he : e.hom ≫ nj = ni :=
    chartSourceSplittingIso_inclusion P valid atlas hA Ty ci' cj' di' dj' hci hcj hdi hdj
  change (a ≪≫ e ≪≫ b.symm).hom ≫ commonOverlapRightInclusion P valid atlas hA i j =
    commonOverlapLeftInclusion P valid atlas hA i j
  exact (congrArg ((a ≪≫ e ≪≫ b.symm).hom ≫ ·) hb.symm).trans
    ((iso_middle_inclusion a b e ni nj he).trans ha)

/-- The actual native source isomorphism lifts to the full category of
quasi-coherent modules on the original overlap scheme. -/
def commonOverlapSourceQCIso (i j : atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map
      (pullback.fst (atlas.cover.f i) (atlas.cover.f j)).op.toLoc).toFunctor.obj
        (commonPieceSource P valid atlas hA i) ≅
    (quasiCoherentModulesPseudofunctor.map
      (pullback.snd (atlas.cover.f i) (atlas.cover.f j)).op.toLoc).toFunctor.obj
        (commonPieceSource P valid atlas hA j) :=
  ObjectProperty.isoMk _ (commonOverlapSourceIso P valid atlas hA i j)

/-- Forgetting the QC overlap isomorphism recovers the constructed native map. -/
theorem commonOverlapSourceQCIso_hom (i j : atlas.cover.I₀) :
    (commonOverlapSourceQCIso P valid atlas hA i j).hom.hom =
      (commonOverlapSourceIso P valid atlas hA i j).hom := rfl

end SHIGURE.StackQuantities.ResidualPieceSources
