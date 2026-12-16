import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveData

/-! # Restrictions of the overlap square before either cocycle is assumed

## Implementation notes

Unlike the argument for descent morphisms in Part II we cannot use
coherence of the target, since this is needed to prove coherence itself.
Naturality of the two pseudofunctor comparisons transports the single
given square to the diagonal or any projection from a triple.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)
variable {F f} {A B : Raw F f}

/-- The square on the original geometric overlap. -/
theorem edge_naturality (m : A ⟶ B) (i j : ι) :
    (F.map (pullback.fst (f i) (f j)).op.toLoc).toFunctor.map (m.app i) ≫
      (edge B i j).hom = (edge A i j).hom ≫
      (F.map (pullback.snd (f i) (f j)).op.toLoc).toFunctor.map (m.app j) :=
  congrFun m.comm (i, j)

/-- Pulling an overlap square along any test gives the two single restrictions. -/
theorem pull_edge_naturality (m : A ⟶ B) (i j : ι) {Y : C}
    (g : Y ⟶ pullback (f i) (f j)) (gp : Y ⟶ U i) (gq : Y ⟶ U j)
    (hp : g ≫ pullback.fst _ _ = gp) (hq : g ≫ pullback.snd _ _ = gq) :
    (F.map gp.op.toLoc).toFunctor.map (m.app i) ≫ pullHom (edge B i j).hom g gp gq hp hq =
      pullHom (edge A i j).hom g gp gq hp hq ≫ (F.map gq.op.toLoc).toFunctor.map (m.app j) := by
  let p := pullback.fst (f i) (f j)
  let q := pullback.snd (f i) (f j)
  let L := Cat.Hom.toNatIso (F.mapComp' p.op.toLoc g.op.toLoc gp.op.toLoc
    (congrArg (fun a => a.op.toLoc) hp))
  let R := Cat.Hom.toNatIso (F.mapComp' q.op.toLoc g.op.toLoc gq.op.toLoc
    (congrArg (fun a => a.op.toLoc) hq))
  let G := (F.map g.op.toLoc).toFunctor
  have s : (F.map gp.op.toLoc).toFunctor.map (m.app i) ≫ L.hom.app (B.obj i) =
      L.hom.app (A.obj i) ≫ G.map ((F.map p.op.toLoc).toFunctor.map (m.app i)) :=
    L.hom.naturality (m.app i)
  have t : G.map ((F.map q.op.toLoc).toFunctor.map (m.app j)) ≫ R.inv.app (B.obj j) =
      R.inv.app (A.obj j) ≫ (F.map gq.op.toLoc).toFunctor.map (m.app j) :=
    R.inv.naturality (m.app j)
  change (F.map gp.op.toLoc).toFunctor.map (m.app i) ≫ L.hom.app (B.obj i) ≫
      G.map (edge B i j).hom ≫ R.inv.app (B.obj j) =
    (L.hom.app (A.obj i) ≫ G.map (edge A i j).hom ≫ R.inv.app (A.obj j)) ≫
      (F.map gq.op.toLoc).toFunctor.map (m.app j)
  simp only [Category.assoc]
  rw [← Category.assoc, s, Category.assoc, ← G.map_comp_assoc, edge_naturality m i j,
    G.map_comp, Category.assoc, t]

end SHIGURE.CoeffPairs.Nerve
