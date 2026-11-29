import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGroupoidLocalSources

/-! # Original residual chart inclusions on the actual relation cover -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualGroupoidSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor Opposite SchemeDescent
open StackGeometry ResidualPieceSources ResidualGroupoidGeometry ResidualChartPairTransport
universe u

/-- Consecutive inverse and forward ambient frames recover the original chart inclusion. -/
private theorem cancel_inverse_frame {K : Type*} [Category* K]
    {A B C : K} (e : A ≅ B) (m : C ⟶ B) : (m ≫ e.inv) ≫ e.hom = m := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Known chart factorizations can replace both inclusions without changing their original
ambient transition square. -/
private theorem normalize_row {K L H : Type*} [Category* K] [Category* L] [Category* H]
    (F : K ⥤ H) (G : L ⥤ H) {A C E : K} {B D N : L} {Z : H}
    (θ : F.obj A ⟶ G.obj B) (ni : A ⟶ C) (nj : B ⟶ D)
    (ci : C ⟶ E) (cj : D ⟶ N) (mi : A ⟶ E) (mj : B ⟶ N)
    (wi : F.obj E ⟶ Z) (wj : G.obj N ⟶ Z)
    (hi : ni ≫ ci = mi) (hj : nj ≫ cj = mj)
    (row : θ ≫ G.map mj ≫ wj = F.map mi ≫ wi) :
    θ ≫ G.map (nj ≫ cj) ≫ wj = F.map (ni ≫ ci) ≫ wi := by
  calc
    θ ≫ G.map (nj ≫ cj) ≫ wj = θ ≫ G.map mj ≫ wj := congrArg (fun z => θ ≫ G.map z ≫ wj) hj
    _ = F.map mi ≫ wi := row
    _ = F.map (ni ≫ ci) ≫ wi := congrArg (fun z => F.map z ≫ wi) hi.symm

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original component embedding recovers its native residual inclusion
when the original Cartesian ambient comparison is applied. -/
theorem commonPieceAmbientMap_factor (i : atlas.cover.I₀) :
    (commonPieceAmbientMap P valid atlas hA i).hom ≫
        (residualAmbientFamily P valid atlas hA).transition
          (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i)) =
      chartInclusionToAmbient P valid atlas hA
        (CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i))
        (atlas.splitting i) (atlas.lawSplitting i) := by
  let E := residualAmbientFamily P valid atlas hA
  let Ti := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i)
  let mi := chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i) (atlas.lawSplitting i)
  haveI : IsIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i))) :=
    (residualAmbientFamily_properties P valid atlas hA).2.1 _
  change (mi ≫ (asIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i)))).inv) ≫
    (asIso (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i)))).hom = mi
  exact cancel_inverse_frame _ _

/-- The actual original groupoid-cover arrows transport the original chart
sources through the written Laws and locally constant splitting comparison. -/
def relationChartIso (i : atlas.cover.I₀ × atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map (relationLeftArrow P atlas hA i).base.op.toLoc).toFunctor.obj
      (commonPieceSource P valid atlas hA i.1) ≅
    (quasiCoherentModulesPseudofunctor.map (relationRightArrow P atlas hA i).base.op.toLoc).toFunctor.obj
      (commonPieceSource P valid atlas hA i.2) :=
  chartPairSourceQCIso P valid atlas hA (relationLeftArrow P atlas hA i) (relationRightArrow P atlas hA i)
    (atlas.splitting i.1) (atlas.splitting i.2) (atlas.lawSplitting i.1) (atlas.lawSplitting i.2)
    (hA.2.2.2.1 i.1) (hA.2.2.2.1 i.2) (hA.2.2.2.2 i.1) (hA.2.2.2.2 i.2)

/-- Normalizing only the original Cartesian chart comparisons preserves
the native original residual inclusion square on the relation cover. -/
theorem relationChartIso_raw_square (i : atlas.cover.I₀ × atlas.cover.I₀) :
    let E := residualAmbientFamily P valid atlas hA
    let gi := relationLeftArrow P atlas hA i
    let gj := relationRightArrow P atlas hA i
    (relationChartIso P valid atlas hA i).hom.hom ≫
        (Scheme.Modules.pullback gj.base).map
          ((commonPieceAmbientMap P valid atlas hA i.2).hom ≫
            E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i.2))) ≫
          E.transition gj =
      (Scheme.Modules.pullback gi.base).map
          ((commonPieceAmbientMap P valid atlas hA i.1).hom ≫
            E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i.1))) ≫
        E.transition gi := by
  let E := residualAmbientFamily P valid atlas hA
  let gi := relationLeftArrow P atlas hA i
  let gj := relationRightArrow P atlas hA i
  let Ti := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i.1)
  let Tj := CoGrothendieck.domainCartesianLift atlas.point (atlas.cover.f i.2)
  let mi := chartInclusionToAmbient P valid atlas hA Ti (atlas.splitting i.1) (atlas.lawSplitting i.1)
  let mj := chartInclusionToAmbient P valid atlas hA Tj (atlas.splitting i.2) (atlas.lawSplitting i.2)
  have row : (relationChartIso P valid atlas hA i).hom.hom ≫
        (Scheme.Modules.pullback gj.base).map mj ≫ E.transition gj =
      (Scheme.Modules.pullback gi.base).map mi ≫ E.transition gi :=
    chartPairSourceIso_ambient P valid atlas hA gi gj
      (atlas.splitting i.1) (atlas.splitting i.2) (atlas.lawSplitting i.1) (atlas.lawSplitting i.2)
      (hA.2.2.2.1 i.1) (hA.2.2.2.1 i.2) (hA.2.2.2.2 i.1) (hA.2.2.2.2 i.2)
  exact normalize_row (Scheme.Modules.pullback gi.base) (Scheme.Modules.pullback gj.base)
    (relationChartIso P valid atlas hA i).hom.hom
    (commonPieceAmbientMap P valid atlas hA i.1).hom (commonPieceAmbientMap P valid atlas hA i.2).hom
    (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i.1)))
    (E.transition (CoGrothendieck.cartesianLift atlas.point (atlas.cover.f i.2))) mi mj
    (E.transition gi) (E.transition gj)
    (commonPieceAmbientMap_factor P valid atlas hA i.1) (commonPieceAmbientMap_factor P valid atlas hA i.2) row

end SHIGURE.StackQuantities.ResidualGroupoidSources
