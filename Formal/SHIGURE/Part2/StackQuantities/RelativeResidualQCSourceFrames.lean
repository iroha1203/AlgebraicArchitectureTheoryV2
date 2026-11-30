import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualSourceFrames

/-! # Native source frames lifted to quasi-coherent modules

The native construction is checked with arbitrary QC objects before the
original descended sources and symmetric-algebra ambient are substituted.
-/
noncomputable section
namespace SHIGURE.SchemeDescent.ResidualQCSourceFrames
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
universe u
/-- The quasi-coherent fibers hold both original source frames before passing to their native
module readouts. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}
/-- The native module pseudofunctor supplies the iterated pullback comparisons underlying the
QC frames. -/
abbrev nativeModules : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} :=
  Scheme.Modules.pseudofunctor.comp CategoryTheory.Bicategory.Adj.forget₁
variable {X Y U W : Scheme.{u}} (s : Y ⟶ X) (w : W ⟶ Y) (f : U ⟶ X) (l : W ⟶ U)
    (fac : l ≫ f = w ≫ s)

/-- The native module comparison gives the original QC iterated pullback frame. -/
def iterationIso (V : Q.obj (.mk (op X))) :
    (Q.map w.op.toLoc).toFunctor.obj ((Q.map s.op.toLoc).toFunctor.obj V) ≅
      (Q.map l.op.toLoc).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj V) :=
  ObjectProperty.isoMk _ ((ResidualSourceFrames.iterationFrame nativeModules s w f l fac).app V.obj)

/-- A native full-source frame lifts to the original arbitrary QC source objects. -/
def sourceIso (M : Q.obj (.mk (op X))) (N : Q.obj (.mk (op U)))
    (e : (Q.map f.op.toLoc).toFunctor.obj M ≅ N) :
    (Q.map w.op.toLoc).toFunctor.obj ((Q.map s.op.toLoc).toFunctor.obj M) ≅
      (Q.map l.op.toLoc).toFunctor.obj N :=
  ObjectProperty.isoMk _ (ResidualSourceFrames.sourceIso nativeModules s w f l fac M.obj
    (((quasiCoherentModulesProperty.prop (.mk (op U))).ι).mapIso e))

/-- Original chart inclusion compatibility passes through the full QC source frame. -/
theorem sourceIso_inclusion (M : Q.obj (.mk (op X))) (N : Q.obj (.mk (op U)))
    (e : (Q.map f.op.toLoc).toFunctor.obj M ≅ N) (V : Q.obj (.mk (op X)))
    (m : M ⟶ V) (n : N ⟶ (Q.map f.op.toLoc).toFunctor.obj V)
    (compatible : e.hom ≫ n = (Q.map f.op.toLoc).toFunctor.map m) :
    (sourceIso s w f l fac M N e).hom ≫ (Q.map l.op.toLoc).toFunctor.map n =
      (Q.map w.op.toLoc).toFunctor.map ((Q.map s.op.toLoc).toFunctor.map m) ≫
        (iterationIso s w f l fac V).hom := by
  apply ObjectProperty.hom_ext
  exact ResidualSourceFrames.sourceIso_inclusion nativeModules s w f l fac M.obj
    (((quasiCoherentModulesProperty.prop (.mk (op U))).ι).mapIso e)
    V.obj m.hom n.hom (congrArg (fun h => h.hom) compatible)

/-- Forgetting the QC iteration frame recovers its actual native module comparison. -/
theorem iterationIso_hom (V : Q.obj (.mk (op X))) :
    (iterationIso s w f l fac V).hom.hom =
      (ResidualSourceFrames.iterationFrame nativeModules s w f l fac).hom.app V.obj := rfl

/-- Forgetting the QC source frame recovers the original native full-source comparison. -/
theorem sourceIso_hom (M : Q.obj (.mk (op X))) (N : Q.obj (.mk (op U)))
    (e : (Q.map f.op.toLoc).toFunctor.obj M ≅ N) :
    (sourceIso s w f l fac M N e).hom.hom =
      (ResidualSourceFrames.sourceIso nativeModules s w f l fac M.obj
        (((quasiCoherentModulesProperty.prop (.mk (op U))).ι).mapIso e)).hom := rfl

end SHIGURE.SchemeDescent.ResidualQCSourceFrames
