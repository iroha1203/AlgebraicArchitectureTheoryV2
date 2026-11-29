import Formal.SHIGURE.Part2.Schemes.FppfPairwiseModuleDescent

/-! # Pullback frames for the original descended source

Only native pseudofunctor composition and a given original chart comparison
are used. This is the frame change needed over the actual atlas relation.
-/
noncomputable section
namespace SHIGURE.SchemeDescent.ResidualSourceFrames
open CategoryTheory CategoryTheory.Pseudofunctor Opposite
universe u v a b
variable {C : Type u} [Category.{v} C]
    (Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
    {X Y U W : C} (s : Y ⟶ X) (w : W ⟶ Y) (f : U ⟶ X) (l : W ⟶ U)
    (fac : l ≫ f = w ≫ s)

/-- The original commuting square compares its two actual iterated pullbacks. -/
def iterationFrame :
    ((Q.map s.op.toLoc).toFunctor ⋙ (Q.map w.op.toLoc).toFunctor) ≅
      ((Q.map f.op.toLoc).toFunctor ⋙ (Q.map l.op.toLoc).toFunctor) :=
  (Cat.Hom.toNatIso (Q.mapComp' s.op.toLoc w.op.toLoc (w ≫ s).op.toLoc rfl)).symm ≪≫
    Cat.Hom.toNatIso (Q.mapComp' f.op.toLoc l.op.toLoc (w ≫ s).op.toLoc
      (congrArg (fun z : W ⟶ X => z.op.toLoc) fac))

variable (M : Q.obj (.mk (op X))) {N : Q.obj (.mk (op U))}
    (e : (Q.map f.op.toLoc).toFunctor.obj M ≅ N)

/-- An original chart comparison gives the full-source frame over the commuting square. -/
def sourceIso :
    (Q.map w.op.toLoc).toFunctor.obj ((Q.map s.op.toLoc).toFunctor.obj M) ≅
      (Q.map l.op.toLoc).toFunctor.obj N :=
  (iterationFrame Q s w f l fac).app M ≪≫ (Q.map l.op.toLoc).toFunctor.mapIso e

/-- The source frame retains an original chart embedding compatibility square. -/
theorem sourceIso_inclusion (V : Q.obj (.mk (op X))) (m : M ⟶ V)
    (n : N ⟶ (Q.map f.op.toLoc).toFunctor.obj V)
    (compatible : e.hom ≫ n = (Q.map f.op.toLoc).toFunctor.map m) :
    (sourceIso Q s w f l fac M e).hom ≫ (Q.map l.op.toLoc).toFunctor.map n =
      (Q.map w.op.toLoc).toFunctor.map ((Q.map s.op.toLoc).toFunctor.map m) ≫
        (iterationFrame Q s w f l fac).hom.app V := by
  change ((iterationFrame Q s w f l fac).hom.app M ≫ (Q.map l.op.toLoc).toFunctor.map e.hom) ≫
      (Q.map l.op.toLoc).toFunctor.map n = _
  rw [Category.assoc, ← Functor.map_comp, compatible]
  exact ((iterationFrame Q s w f l fac).hom.naturality m).symm

end SHIGURE.SchemeDescent.ResidualSourceFrames
