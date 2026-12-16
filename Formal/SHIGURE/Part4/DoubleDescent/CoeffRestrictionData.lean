import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveData
import Formal.SHIGURE.Part4.DoubleDescent.TransitionChange

/-! # Changing the coefficient diagram in Definition 10.4

## Implementation notes

Write the pseudonaturality equations with the inverses of the
composition constraints. This is the direction of the pullback
comparisons on polynomial models. A strict commutation requirement
would discard the chosen identifications in the mixed square.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w
variable {C : Type u} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}

variable (F G) in
/-- Restriction on all fibers with the two coherence equations of §10.3. -/
structure DiagramRestriction where
  cut (X : C) : F.obj (.mk (op X)) ⥤ G.obj (.mk (op X))
  exchange {X Y : C} (f : Y ⟶ X) :
    cut X ⋙ (G.map f.op.toLoc).toFunctor ≅ (F.map f.op.toLoc).toFunctor ⋙ cut Y
  unit {X : C} (A : F.obj (.mk (op X))) :
    (exchange (𝟙 X)).hom.app A ≫ (cut X).map ((F.mapId (.mk (op X))).hom.toNatTrans.app A) =
      (G.mapId (.mk (op X))).hom.toNatTrans.app ((cut X).obj A)
  comp {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y) (A : F.obj (.mk (op X))) :
    (G.map g.op.toLoc).toFunctor.map ((exchange f).hom.app A) ≫
        (exchange g).hom.app ((F.map f.op.toLoc).toFunctor.obj A) ≫
        (cut Z).map ((F.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app A) =
      (G.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app ((cut X).obj A) ≫
        (exchange (g ≫ f)).hom.app A

namespace DiagramRestriction
variable [HasPullbacks C] (R : DiagramRestriction F G)
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- Restrict each coefficient chart. -/
def onCharts (U : ι → C) : Charts F U ⥤ Charts G U := Functor.pi fun i => R.cut (U i)

/-- Restrict each actual fiber product. -/
def onPairs : Overlaps F f ⥤ Overlaps G f :=
  Functor.pi fun a => R.cut (pullback (f a.1) (f a.2))

/-- The two exchanges on the two projections before imposing descent equations. -/
def reduct : Transition.Change (source F f) (target F f) (source G f) (target G f)
    (R.onCharts U) (R.onPairs f) :=
  ⟨NatIso.pi' fun a => Functor.isoWhiskerLeft
      (Pi.eval (fun i => F.obj (.mk (op (U i)))) a.1)
      (R.exchange (pullback.fst (f a.1) (f a.2))),
    NatIso.pi' fun a => Functor.isoWhiskerLeft
      (Pi.eval (fun i => F.obj (.mk (op (U i)))) a.2)
      (R.exchange (pullback.snd (f a.1) (f a.2)))⟩

end DiagramRestriction
end SHIGURE.CoeffPairs.Nerve
