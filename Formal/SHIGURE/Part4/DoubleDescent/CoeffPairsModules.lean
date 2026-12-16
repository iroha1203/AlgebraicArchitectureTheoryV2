import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsMaps
import Formal.SHIGURE.Part2.Schemes.Effective.FppfStack

/-! # Quasi-coherent modules on the original coefficient covers

The module case of Theorem 10.3 uses the two stack results of Part II.
Evaluating the counit at the original charts recovers their identifications
with the pullbacks of the glued module. The equations use θ from the
second chart to the first as in Definition 10.2.
-/

noncomputable section
namespace SHIGURE.CoeffPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u
variable {X : Scheme.{u}}

/-- Part II's coefficient pseudofunctor includes every module map. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- Theorem 10.3 for quasi-coherent modules and all module maps on the
actual double and triple fiber products of any fppf covering family. -/
theorem fppfModules_isEquivalence (cover : FppfCover.{u,t} X) :
    (comparison Q cover.f).IsEquivalence := by
  letI : (Q.toDescentData cover.f).IsEquivalence := fppfModuleComparison_isEquivalence cover
  exact comparisonIsEquivalence Q cover.f

/-- The Zariski case of Theorem 10.3 uses the open-cover gluing result
of Part II, allowing an arbitrary universe of indices. -/
theorem zariskiModules_isEquivalence (cover : Scheme.OpenCover.{t} X) :
    (comparison Q cover.f).IsEquivalence := by
  letI : (Q.toDescentData cover.f).IsEquivalence := openCoverComparison_isEquivalence_anySize cover
  exact comparisonIsEquivalence Q cover.f

/-- The fppf comparison recovers every original module and transition
from a single quasi-coherent module on the coefficient scheme. -/
theorem fppfModules_glue (cover : FppfCover.{u,t} X) (D : Data Q cover.f) :
    ∃ M : Q.obj (.mk (op X)),
    ∃ e : ∀ i, (Q.map (cover.f i).op.toLoc).toFunctor.obj M ≅ D.obj i,
    ∀ i j, (((comparison Q cover.f).obj M).overlap i j).inv ≫
        (Q.map (pullback.fst (cover.f i) (cover.f j)).op.toLoc).toFunctor.map (e i).hom =
      (Q.map (pullback.snd (cover.f i) (cover.f j)).op.toLoc).toFunctor.map (e j).hom ≫
        (D.overlap i j).inv := by
  letI := fppfModules_isEquivalence cover
  let ε := (comparison Q cover.f).objObjPreimageIso D
  exact ⟨(comparison Q cover.f).objPreimage D,
    fun i => (descentEvaluation Q cover.f i).mapIso ((extend Q cover.f).mapIso ε),
    theta_comm ε.hom⟩

/-- The Zariski identifications recovered by the comparison intertwine
the specified θ on every original double intersection. -/
theorem zariskiModules_glue (cover : Scheme.OpenCover.{t} X) (D : Data Q cover.f) :
    ∃ M : Q.obj (.mk (op X)),
    ∃ e : ∀ i, (Q.map (cover.f i).op.toLoc).toFunctor.obj M ≅ D.obj i,
    ∀ i j, (((comparison Q cover.f).obj M).overlap i j).inv ≫
        (Q.map (pullback.fst (cover.f i) (cover.f j)).op.toLoc).toFunctor.map (e i).hom =
      (Q.map (pullback.snd (cover.f i) (cover.f j)).op.toLoc).toFunctor.map (e j).hom ≫
        (D.overlap i j).inv := by
  letI := zariskiModules_isEquivalence cover
  let ε := (comparison Q cover.f).objObjPreimageIso D
  exact ⟨(comparison Q cover.f).objPreimage D,
    fun i => (descentEvaluation Q cover.f i).mapIso ((extend Q cover.f).mapIso ε),
    theta_comm ε.hom⟩

end SHIGURE.CoeffPairs
