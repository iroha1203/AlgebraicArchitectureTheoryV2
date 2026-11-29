import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualQCSourceFrames

/-! # Constructed quasi-coherent source frame packages

The original chart comparison and its inclusion equation construct source and
ambient frames together with their proved inclusion square and native readouts.

## Implementation notes

The factory has a checked opaque body. Downstream specializations use its
output projections and the proved native readouts, so they retain the full
original source without expanding the module pullback construction. Every
field is constructed from the existing source frame API; the inputs remain
the ordinary modules, original comparison, and inclusion compatibility.
-/

noncomputable section
namespace SHIGURE.SchemeDescent.ResidualQCSourceFramePackages
open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite
universe u

/-- The genuine quasi-coherent module pseudofunctor containing both frames. -/
private abbrev Q := quasiCoherentModulesPseudofunctor.{u}

/-- The genuine native module pseudofunctor used by the original readouts. -/
private abbrev R : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} :=
  Scheme.Modules.pseudofunctor.comp CategoryTheory.Bicategory.Adj.forget₁

/-- The proved outputs of the original chart frame construction.
The compatibility proof is retained as an input index to keep the output
factory's ordinary input interface uniform; its mathematical use is the
construction of `inclusion`, rather than an additional selectable field. -/
structure FramePackage {X Y U W : Scheme.{u}}
    (s : Y ⟶ X) (w : W ⟶ Y) (f : U ⟶ X) (l : W ⟶ U)
    (fac : l ≫ f = w ≫ s)
    (M : Q.obj (.mk (op X))) (N : Q.obj (.mk (op U)))
    (e : (Q.map f.op.toLoc).toFunctor.obj M ≅ N)
    (V : Q.obj (.mk (op X))) (m : M ⟶ V)
    (n : N ⟶ (Q.map f.op.toLoc).toFunctor.obj V)
    (compatible : e.hom ≫ n = (Q.map f.op.toLoc).toFunctor.map m) where
  /-- The actual full-source frame obtained from the original chart comparison. -/
  sourceIso : (Q.map w.op.toLoc).toFunctor.obj ((Q.map s.op.toLoc).toFunctor.obj M) ≅
    (Q.map l.op.toLoc).toFunctor.obj N
  /-- The actual ambient iteration frame over the same commuting square. -/
  ambientIso : (Q.map w.op.toLoc).toFunctor.obj ((Q.map s.op.toLoc).toFunctor.obj V) ≅
    (Q.map l.op.toLoc).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj V)
  /-- The constructed full-source frame preserves the original inclusion. -/
  inclusion : sourceIso.hom ≫ (Q.map l.op.toLoc).toFunctor.map n =
    (Q.map w.op.toLoc).toFunctor.map ((Q.map s.op.toLoc).toFunctor.map m) ≫ ambientIso.hom
  /-- The ambient frame reads the original native pseudofunctor comparison. -/
  ambient_native : ambientIso.hom.hom =
    (ResidualSourceFrames.iterationFrame R s w f l fac).hom.app V.obj
  /-- The source frame reads the original native full-source comparison. -/
  source_native : sourceIso.hom.hom =
    (ResidualSourceFrames.sourceIso R s w f l fac M.obj
      (((quasiCoherentModulesProperty.prop (.mk (op U))).ι).mapIso e)).hom

variable {X Y U W : Scheme.{u}}
    (s : Y ⟶ X) (w : W ⟶ Y) (f : U ⟶ X) (l : W ⟶ U)
    (fac : l ≫ f = w ≫ s)
    (M : Q.obj (.mk (op X))) (N : Q.obj (.mk (op U)))
    (e : (Q.map f.op.toLoc).toFunctor.obj M ≅ N)
    (V : Q.obj (.mk (op X))) (m : M ⟶ V)
    (n : N ⟶ (Q.map f.op.toLoc).toFunctor.obj V)
    (compatible : e.hom ≫ n = (Q.map f.op.toLoc).toFunctor.map m)

/-- The original comparison and inclusion equation construct all frame outputs.
The opaque body is checked using the genuine QC and native source-frame API;
its projections provide the later specialization interface. -/
opaque ofCompatible : FramePackage s w f l fac M N e V m n compatible :=
  { sourceIso := ResidualQCSourceFrames.sourceIso s w f l fac M N e
    ambientIso := ResidualQCSourceFrames.iterationIso s w f l fac V
    inclusion := ResidualQCSourceFrames.sourceIso_inclusion s w f l fac M N e V m n compatible
    ambient_native := ResidualQCSourceFrames.iterationIso_hom s w f l fac V
    source_native := ResidualQCSourceFrames.sourceIso_hom s w f l fac M N e }

end SHIGURE.SchemeDescent.ResidualQCSourceFramePackages
