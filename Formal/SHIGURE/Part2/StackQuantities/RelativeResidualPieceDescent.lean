import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceEmbeddings
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceAmbientComparisons
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualFlatDescentMono
import Formal.SHIGURE.Part2.Schemes.FppfPairwiseMonoCoherence

/-! # Descent of the original common-cover residual source

Original chart sources and their constructed overlap isomorphisms provide
the source datum. Unit and cocycle are derived from actual ambient embeddings.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualPieceBaseGeometry ResidualPieceAmbientComparisons
universe u

section ChartSquare

variable {X : Scheme.{u}} (c : FppfCover.{u,u} X) (i j : c.I₀)
    (D : FppfModuleDescentData c)
    {A : quasiCoherentModulesPseudofunctor.obj (.mk (op (c.X i)))}
    {B : quasiCoherentModulesPseudofunctor.obj (.mk (op (c.X j)))}
    (fi : A ⟶ D.obj i) (fj : B ⟶ D.obj j)
    (θ : (quasiCoherentModulesPseudofunctor.map (pullback.fst (c.f i) (c.f j)).op.toLoc).toFunctor.obj A ≅
      (quasiCoherentModulesPseudofunctor.map (pullback.snd (c.f i) (c.f j)).op.toLoc).toFunctor.obj B)

/-- The square for chart inclusions into a fixed descent datum. Keeping the datum explicit
lets the kernel compare the two presentations before specializing their pullbacks. -/
private def ChartOverlapSquare : Prop :=
  (quasiCoherentModulesPseudofunctor.map (pullback.fst (c.f i) (c.f j)).op.toLoc).toFunctor.map fi ≫
        (descentOverlapIso D i j).hom =
      θ.hom ≫ (quasiCoherentModulesPseudofunctor.map (pullback.snd (c.f i) (c.f j)).op.toLoc).toFunctor.map fj

/-- Read the chart-inclusion square as an equality of pulled-back morphisms. -/
private theorem chartOverlapSquare_eq (h : ChartOverlapSquare c i j D fi fj θ) :
    (quasiCoherentModulesPseudofunctor.map (pullback.fst (c.f i) (c.f j)).op.toLoc).toFunctor.map fi ≫
        (descentOverlapIso D i j).hom =
      θ.hom ≫ (quasiCoherentModulesPseudofunctor.map (pullback.snd (c.f i) (c.f j)).op.toLoc).toFunctor.map fj := h

end ChartSquare

/-- Lift the native overlap square to the quasi-coherent fiber before specializing the
chart sources to residual modules. The two equations identify their actual chart inclusions. -/
private theorem qcAmbientOverlap {F : StackGeometry.SchemePF.{u}} (E : ModuleOnStackData F)
    (qc : E.IsQuasiCoherent) (cart : E.IsCartesian) (coh : E.IsCoherent)
    {X : Scheme.{u}} (x : F.obj (.mk (op X))) (c : FppfCover.{u,u} X) (i j : c.I₀)
    (A : quasiCoherentModulesPseudofunctor.obj (.mk (op (c.X i))))
    (B : quasiCoherentModulesPseudofunctor.obj (.mk (op (c.X j))))
    (mi : A.obj ⟶ E.module (CoGrothendieck.domainCartesianLift x (c.f i)))
    (mj : B.obj ⟶ E.module (CoGrothendieck.domainCartesianLift x (c.f j)))
    (fi : A ⟶ (quasiCoherentModulesPseudofunctor.map (c.f i).op.toLoc).toFunctor.obj
      ⟨E.module ⟨X, x⟩, qc ⟨X, x⟩⟩)
    (fj : B ⟶ (quasiCoherentModulesPseudofunctor.map (c.f j).op.toLoc).toFunctor.obj
      ⟨E.module ⟨X, x⟩, qc ⟨X, x⟩⟩)
    (hi : letI := cart (CoGrothendieck.cartesianLift x (c.f i))
      fi.hom = mi ≫ (asIso (E.transition (CoGrothendieck.cartesianLift x (c.f i)))).inv)
    (hj : letI := cart (CoGrothendieck.cartesianLift x (c.f j))
      fj.hom = mj ≫ (asIso (E.transition (CoGrothendieck.cartesianLift x (c.f j)))).inv)
    (θ : (quasiCoherentModulesPseudofunctor.map (pullback.fst (c.f i) (c.f j)).op.toLoc).toFunctor.obj A ≅
      (quasiCoherentModulesPseudofunctor.map (pullback.snd (c.f i) (c.f j)).op.toLoc).toFunctor.obj B)
    (row : θ.hom.hom ≫ (Scheme.Modules.pullback (pullback.snd (c.f i) (c.f j))).map mj ≫
        E.transition (overlapRight x c i j) =
      (Scheme.Modules.pullback (pullback.fst (c.f i) (c.f j))).map mi ≫ E.transition (overlapLeft x c i j)) :
    ChartOverlapSquare c i j ((fppfModuleComparison c).obj ⟨E.module ⟨X, x⟩, qc ⟨X, x⟩⟩) fi fj θ := by
  unfold ChartOverlapSquare
  apply ObjectProperty.hom_ext
  change (Scheme.Modules.pullback _).map fi.hom ≫ _ = θ.hom.hom ≫ (Scheme.Modules.pullback _).map fj.hom
  rw [hi, hj]
  exact (ambientOverlap_inclusion_comm E qc cart coh x c i j A.obj B.obj mi mj θ.hom.hom row).symm

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The ambient descent datum is the actual pullback of the original
atlas symmetric-algebra module on the original common cover. -/
def commonAmbientDescentData : FppfModuleDescentData atlas.cover :=
  (fppfModuleComparison atlas.cover).obj (ambientOnAtlas P valid atlas hA)

/-- The original residual overlap preserves the actual canonical ambient
descent map after its original chart comparisons are normalized. -/
theorem commonOverlapAmbient_comm (i j : atlas.cover.I₀) :
    (quasiCoherentModulesPseudofunctor.map (pullback.fst (atlas.cover.f i) (atlas.cover.f j)).op.toLoc).toFunctor.map
        (commonPieceAmbientMap P valid atlas hA i) ≫
      (descentOverlapIso (commonAmbientDescentData P valid atlas hA) i j).hom =
    (commonOverlapSourceQCIso P valid atlas hA i j).hom ≫
      (quasiCoherentModulesPseudofunctor.map (pullback.snd (atlas.cover.f i) (atlas.cover.f j)).op.toLoc).toFunctor.map
        (commonPieceAmbientMap P valid atlas hA j) := by
  apply chartOverlapSquare_eq atlas.cover i j (commonAmbientDescentData P valid atlas hA)
  exact qcAmbientOverlap (residualAmbientFamily P valid atlas hA)
    (residualAmbientFamily_properties P valid atlas hA).1
    (residualAmbientFamily_properties P valid atlas hA).2.1
    (residualAmbientFamily_properties P valid atlas hA).2.2 atlas.point atlas.cover i j
    (commonPieceSource P valid atlas hA i) (commonPieceSource P valid atlas hA j)
    (chartInclusionToAmbient P valid atlas hA _ (atlas.splitting i) (atlas.lawSplitting i))
    (chartInclusionToAmbient P valid atlas hA _ (atlas.splitting j) (atlas.lawSplitting j))
    (commonPieceAmbientMap P valid atlas hA i) (commonPieceAmbientMap P valid atlas hA j)
    rfl rfl (commonOverlapSourceQCIso P valid atlas hA i j)
    (commonOverlapSourceIso_ambient P valid atlas hA i j)

end SHIGURE.StackQuantities.ResidualPieceSources
