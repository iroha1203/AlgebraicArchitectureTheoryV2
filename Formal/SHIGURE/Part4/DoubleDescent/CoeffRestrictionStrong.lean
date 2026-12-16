import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionData

/-! # The strong transformation underlying restriction in Definition 10.4

## Implementation notes

The Chapter 7 comparisons go from iterated pullback to pullback along
the composite. The component presentation in `DiagramRestriction` uses this
direction to compare raw edges before the unit and cocycle tests.
Part II's descent functor works on already checked data. To use the
same restriction with that API, invert the naturality isomorphisms
and compare both coherence laws with mathlib's `StrongTrans`.
-/

noncomputable section
namespace SHIGURE.CoeffPairs.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b w
variable {C : Type u} [Category.{v} C]
  {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}

namespace DiagramRestriction
variable (R : DiagramRestriction F G)

/-- With the coherent exchanges of §10.3 the declaration restriction is
a strong transformation in the sense used for descent in Part II. -/
def toStrongTrans : StrongTrans F G where
  app X := (R.cut X.as.unop).toCatHom
  naturality f := Cat.Hom.isoMk (R.exchange f.as.unop).symm
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have h : η = 𝟙 _ := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    change (R.exchange (𝟙 X.as.unop)).inv.app A ≫
      (G.mapId X).hom.toNatTrans.app ((R.cut X.as.unop).obj A) =
      (R.cut X.as.unop).map ((F.mapId X).hom.toNatTrans.app A) ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact (Iso.inv_comp_eq ((R.exchange (𝟙 X.as.unop)).app A)).mpr (R.unit A).symm
  naturality_comp f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    let k := f.as.unop
    let l := g.as.unop
    let L := (G.map g).toFunctor.mapIso ((R.exchange k).app A) ≪≫
      (R.exchange l).app ((F.map f).toFunctor.obj A) ≪≫
      (R.cut _).mapIso ((Cat.Hom.toNatIso (F.mapComp f g)).symm.app A)
    let J := ((Cat.Hom.toNatIso (G.mapComp f g)).symm.app ((R.cut _).obj A)) ≪≫
      (R.exchange (l ≫ k)).app A
    have h : L = J := Iso.ext (R.comp k l A)
    have e := congrArg Iso.inv h.symm
    simp only [L, J, Iso.trans_inv, Functor.mapIso_inv, Category.assoc] at e
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact e

/-- The comparison with mathlib keeps the original declaration functor at each base. -/
theorem toStrongTrans_app (X : C) :
    (R.toStrongTrans.app (.mk (op X))).toFunctor = R.cut X := rfl

/-- In Definition 10.4 the exchange is inverse to mathlib's naturality isomorphism. -/
theorem toStrongTrans_naturality {X Y : C} (f : Y ⟶ X) :
    Cat.Hom.toNatIso (R.toStrongTrans.naturality f.op.toLoc) = (R.exchange f).symm := rfl

end DiagramRestriction
end SHIGURE.CoeffPairs.Nerve
