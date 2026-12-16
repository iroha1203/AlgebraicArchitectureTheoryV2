import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsFunctor

/-! # The comparison on actual pairs and on arbitrary tests (Definition 10.2) -/

noncomputable section
namespace SHIGURE.CoeffPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}

/-- After evaluation and extension, each chart is unchanged and the
comparison on every test is the prescribed one. -/
def recover (D : F.DescentData f) : (extend F f).obj (restrict D) ≅ D :=
  DescentData.isoMk (fun i => Iso.refl (D.obj i)) (by
    intro Y q i j x y hx hy
    simp only [Iso.refl_hom, restrict_hom]
    let m := D.hom q x y hx hy
    exact (congrArg (· ≫ m) ((F.map x.op.toLoc).toFunctor.map_id (D.obj i))).trans
      ((Category.id_comp m).trans ((Category.comp_id m).symm.trans
        (congrArg (m ≫ ·) ((F.map y.op.toLoc).toFunctor.map_id (D.obj j)).symm))))

/-- The opposite round trip is also the identity on all local objects. -/
def restore (D : Data F f) : (evaluate F f).obj ((extend F f).obj D) ≅ D where
  hom := InducedCategory.homMk (recover ((extend F f).obj D)).hom
  inv := InducedCategory.homMk (recover ((extend F f).obj D)).inv
  hom_inv_id := hom_ext fun _ => Category.id_comp (𝟙 _)
  inv_hom_id := hom_ext fun _ => Category.id_comp (𝟙 _)

variable (F) (f)

/-- Evaluation at the double and triple fiber products gives the
same descent category, with the actual extension as its inverse. -/
def equivalence : F.DescentData f ≌ Data F f where
  functor := evaluate F f
  inverse := extend F f
  unitIso := NatIso.ofComponents (fun D => (recover D).symm) (by
    intro A B m
    apply DescentData.hom_ext
    intro i
    exact (Category.comp_id (m.hom i)).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents restore (by
    intro A B m
    exact hom_ext fun i =>
      (Category.comp_id (m.hom.hom i)).trans (Category.id_comp _).symm)
  functor_unitIso_comp A := hom_ext fun _ => Category.id_comp (𝟙 _)

/-- Any stack comparison on the given family yields effective descent
in the fiber-product presentation, with the same forward functor. -/
instance comparisonIsEquivalence [(F.toDescentData f).IsEquivalence] :
    (comparison F f).IsEquivalence :=
  ((F.toDescentData f).asEquivalence.trans (equivalence F f)).isEquivalence_functor

end SHIGURE.CoeffPairs
