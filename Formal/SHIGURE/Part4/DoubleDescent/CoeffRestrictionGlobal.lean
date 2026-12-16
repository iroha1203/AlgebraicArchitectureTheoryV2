import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionData
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveComparison

/-! # Restriction of the global coefficient comparison in Theorem 10.6

## Implementation notes

The two projections of an overlap give factorizations of a common map.
Use the composition comparisons for these factorizations to identify
both routes with restriction along that map. Strict equality of the
two iterated pullbacks would lose the comparisons in (10.1).
The square lives in the category of transitions, so constructing the
isomorphism needs no choice of inverse to the descent equivalence.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve.DiagramRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w

/-- For (10.1), two squares over the common restriction give the square for the
transition. Only the endpoint comparisons and composition constraints are inverted. -/
private theorem canonical_square {D E : Type b} [Category.{a} D] [Category.{a} E]
    (K : D ⥤ E) {T P Q : D} {T' P' Q' I J : E}
    (l : T ≅ P) (r : T ≅ Q) (l' : T' ≅ P') (r' : T' ≅ Q')
    (x : P' ⟶ I) (y : Q' ⟶ J) (s : I ≅ K.obj P) (t : J ≅ K.obj Q)
    (z : T' ⟶ K.obj T)
    (hx : x ≫ s.hom ≫ K.map l.inv = l'.inv ≫ z)
    (hy : y ≫ t.hom ≫ K.map r.inv = r'.inv ≫ z) :
    x ≫ s.hom ≫ K.map (l.inv ≫ r.hom) ≫ t.inv = (l'.inv ≫ r'.hom) ≫ y := by
  apply (cancel_mono t.hom).mp
  apply (cancel_mono (K.map r.inv)).mp
  simp only [K.map_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.map_hom_inv_id,
    Category.comp_id]
  rw [hx, hy, Iso.hom_inv_id_assoc]

variable {C : Type u} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  (R : DiagramRestriction F G) {X Y Z : C}

/-- Theorem 10.6 uses the comparison of Definition 10.4 at a specified common
composite, so either projection can supply the factorization. -/
private def compositeAt (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b})
    (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X) (h : g ≫ f = q) (A : F.obj (.mk (op X))) :
    (F.map q.op.toLoc).toFunctor.obj A ≅
      (F.map g.op.toLoc).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj A) :=
  (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc g.op.toLoc q.op.toLoc
    (congrArg (fun m => m.op.toLoc) h))).app A

/-- The composition law of §10.3 gives the comparison on one factorization
of the common restriction used in (10.1). -/
private theorem exchange_composite (f : Y ⟶ X) (g : Z ⟶ Y) (q : Z ⟶ X)
    (h : g ≫ f = q) (A : F.obj (.mk (op X))) :
    (G.map g.op.toLoc).toFunctor.map ((R.exchange f).hom.app A) ≫
        (R.exchange g).hom.app ((F.map f.op.toLoc).toFunctor.obj A) ≫
        (R.cut Z).map (compositeAt F f g q h A).inv =
      (compositeAt G f g q h ((R.cut X).obj A)).inv ≫ (R.exchange q).hom.app A := by
  subst q
  unfold compositeAt
  erw [F.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc,
    G.mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  exact R.comp f g A

variable [HasPullbacks C] {ι : Type t} {U : ι → C} (f : ∀ i, U i ⟶ X)

/-- On the fiber products of Definition 10.4, the two composition laws make
the chart exchanges preserve the canonical transitions of Theorem 10.6. -/
private def exchangeApp (A : F.obj (.mk (op X))) :
    ((compare G f).obj ((R.cut X).obj A)).obj ≅
      (R.reduct f).move ((compare F f).obj A).obj := by
  refine Transition.isoMk (Pi.isoMk fun i => (R.exchange (f i)).app A) ?_
  funext a
  let p := pullback.fst (f a.1) (f a.2)
  let r := pullback.snd (f a.1) (f a.2)
  let q := p ≫ f a.1
  have h : r ≫ f a.2 = q := pullback.condition.symm
  exact canonical_square (R.cut _)
    (compositeAt F (f a.1) p q rfl A) (compositeAt F (f a.2) r q h A)
    (compositeAt G (f a.1) p q rfl ((R.cut X).obj A))
    (compositeAt G (f a.2) r q h ((R.cut X).obj A))
    ((G.map p.op.toLoc).toFunctor.map ((R.exchange (f a.1)).hom.app A))
    ((G.map r.op.toLoc).toFunctor.map ((R.exchange (f a.2)).hom.app A))
    ((R.exchange p).app ((F.map (f a.1).op.toLoc).toFunctor.obj A))
    ((R.exchange r).app ((F.map (f a.2).op.toLoc).toFunctor.obj A))
    ((R.exchange q).hom.app A)
    (R.exchange_composite (f a.1) p q rfl A) (R.exchange_composite (f a.2) r q h A)

/-- Theorem 10.6, global comparison step. Given the coherent exchanges of
§10.3 and actual fiber products, restriction commutes with the coefficient
comparison naturally on all global morphisms. -/
def compareReductIso :
    R.cut X ⋙ compare G f ⋙ (valid G f).ι ≅
      compare F f ⋙ (valid F f).ι ⋙ (R.reduct f).apply :=
  NatIso.ofComponents (R.exchangeApp f) (by
    intro A B g
    apply Transition.hom_ext
    funext i
    exact (R.exchange (f i)).hom.naturality g)

/-- Theorem 10.6, local identification. For each chart of the given family
the comparison retains the prescribed exchange of §10.3. -/
theorem compareReductIso_hom_app (A : F.obj (.mk (op X))) (i : ι) :
    ((R.compareReductIso f).hom.app A).app i = (R.exchange (f i)).hom.app A := rfl

/-- Theorem 10.6, inverse local identification for the same chart exchange. -/
theorem compareReductIso_inv_app (A : F.obj (.mk (op X))) (i : ι) :
    ((R.compareReductIso f).inv.app A).app i = (R.exchange (f i)).inv.app A := rfl

end SHIGURE.CoeffPairs.Nerve.DiagramRestriction
