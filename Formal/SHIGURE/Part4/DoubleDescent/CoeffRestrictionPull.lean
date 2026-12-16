import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionData

/-! # Pulling back a restricted coefficient transition in Theorem 10.6

## Implementation notes

Keep the given names for the two composites with the projections. This
lets consecutive edges use exactly the same middle vertex on a triple
overlap. We cancel the comparison isomorphisms in an ordinary category
before specializing to the fibers. Strict commutation would lose the
pullback comparisons required by Definition 10.4.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve.DiagramRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w

/-- Theorem 10.6, auxiliary calculation for `pull_edge`. The two outer squares
are the composition laws of the exchange, and the middle square is its
naturality on the overlap arrow. -/
private theorem conjugate_pull {D D' E : Type b}
    [Category.{a} D] [Category.{a} D'] [Category.{a} E] (H : D ⥤ E) (K : D' ⥤ E)
    {B C X Y : D} {B' C' X' Y' : D'} {U V : E} (φ : B ⟶ C) (ψ : B' ⟶ C')
    (s : K.obj B' ≅ H.obj B) (t : K.obj C' ≅ H.obj C)
    (L : X ≅ B) (M : Y ≅ C) (i : X' ≅ B') (j : Y' ≅ C')
    (c : U ≅ K.obj X') (d : V ≅ K.obj Y') (e : U ≅ H.obj X) (f : V ≅ H.obj Y)
    (h : K.map i.hom ≫ s.hom ≫ H.map L.inv = c.inv ≫ e.hom)
    (k : K.map j.hom ≫ t.hom ≫ H.map M.inv = d.inv ≫ f.hom)
    (n : K.map ψ ≫ t.hom = s.hom ≫ H.map φ) :
    c.hom ≫ K.map (i.hom ≫ ψ ≫ j.inv) ≫ d.inv =
      e.hom ≫ H.map (L.hom ≫ φ ≫ M.inv) ≫ f.inv := by
  rw [← cancel_epi c.inv, ← cancel_mono f.hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    K.map_comp, H.map_comp]
  rw [← k, ← K.map_comp_assoc j.inv j.hom, j.inv_hom_id, K.map_id, Category.id_comp,
    ← Category.assoc (K.map ψ), n, Category.assoc, ← Category.assoc c.inv, ← h,
    Category.assoc, Category.assoc, ← H.map_comp_assoc L.inv L.hom, L.inv_hom_id,
    H.map_id, Category.id_comp]

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}} (R : DiagramRestriction F G)
  {X : C} {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- Theorem 10.6, restriction API for the diagonal and triple tests. For
any map to a coefficient overlap, the two projection equations identify
the endpoints. The exchange of Definition 10.4 then transports the edge
before imposing either descent equation. -/
theorem pull_edge (A : Raw F f) (i j : ι) {Y : C} (g : Y ⟶ pullback (f i) (f j))
    (p : Y ⟶ U i) (q : Y ⟶ U j) (h : g ≫ pullback.fst _ _ = p)
    (k : g ≫ pullback.snd _ _ = q) :
    pullHom (edge ((R.reduct f).move A) i j).hom g p q h k =
      ((R.exchange p).app (A.obj i)).hom ≫
        (R.cut Y).map (pullHom (edge A i j).hom g p q h k) ≫
        ((R.exchange q).app (A.obj j)).inv := by
  subst p q
  let l := pullback.fst (f i) (f j)
  let r := pullback.snd (f i) (f j)
  unfold pullHom
  erw [G.mapComp'_eq_mapComp l.op.toLoc g.op.toLoc, G.mapComp'_eq_mapComp r.op.toLoc g.op.toLoc,
    F.mapComp'_eq_mapComp l.op.toLoc g.op.toLoc, F.mapComp'_eq_mapComp r.op.toLoc g.op.toLoc]
  exact conjugate_pull (R.cut Y) (G.map g.op.toLoc).toFunctor
    ((F.map g.op.toLoc).toFunctor.map (edge A i j).hom)
    ((R.cut (pullback (f i) (f j))).map (edge A i j).hom)
    ((R.exchange g).app ((F.map l.op.toLoc).toFunctor.obj (A.obj i)))
    ((R.exchange g).app ((F.map r.op.toLoc).toFunctor.obj (A.obj j)))
    ((Cat.Hom.toNatIso (F.mapComp l.op.toLoc g.op.toLoc)).app (A.obj i))
    ((Cat.Hom.toNatIso (F.mapComp r.op.toLoc g.op.toLoc)).app (A.obj j))
    ((R.exchange l).app (A.obj i)) ((R.exchange r).app (A.obj j))
    ((Cat.Hom.toNatIso (G.mapComp l.op.toLoc g.op.toLoc)).app ((R.cut (U i)).obj (A.obj i)))
    ((Cat.Hom.toNatIso (G.mapComp r.op.toLoc g.op.toLoc)).app ((R.cut (U j)).obj (A.obj j)))
    ((R.exchange (g ≫ l)).app (A.obj i)) ((R.exchange (g ≫ r)).app (A.obj j))
    (R.comp l g (A.obj i)) (R.comp r g (A.obj j))
    ((R.exchange g).hom.naturality (edge A i j).hom)

end SHIGURE.CoeffPairs.Nerve.DiagramRestriction
