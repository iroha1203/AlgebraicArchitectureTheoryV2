import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsCategory

/-! # Recover the actual pairwise isomorphisms from all tests (Definition 10.2) -/

noncomputable section
namespace SHIGURE.CoeffPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  (D : F.DescentData f)

/-- Pull back the actual transition along a given map to the overlap,
even if it is not written as a pullback lift. -/
theorem comparison_on {T : C} {i j : ι} (g : T ⟶ pullback (f i) (f j))
    (q : T ⟶ X) (x : T ⟶ U i) (y : T ⟶ U j)
    (hx : g ≫ pullback.fst _ _ = x) (hy : g ≫ pullback.snd _ _ = y)
    (ax : x ≫ f i = q) (ay : y ≫ f j = q) :
    pullHom (descentOverlapIso D i j).hom g x y hx hy = D.hom q x y ax ay :=
  D.pullHom_hom g _ q (by rw [← Category.assoc, hx, ax]) _ _ rfl pullback.condition.symm
    x y hx hy

/-- Evaluate the descent isomorphism at the actual double fiber products. -/
def restrict : Data F f :=
  (show PairwiseDescentData F f from {
    obj := D.obj
    overlap := descentOverlapIso D
    unit := by
      intro i
      rw [comparison_on D _ (f i) _ _ _ _ (Category.id_comp _) (Category.id_comp _)]
      exact D.hom_self _ _ (Category.id_comp _)
    cocycle := by
      intro i j k
      let q := pairwiseTripleFirst f i j k ≫ f i
      have ha : pairwiseTripleFirst f i j k ≫ f i = q := rfl
      have hb : pairwiseTripleMiddle f i j k ≫ f j = q := by
        change (_ ≫ pullback.snd (f i) (f j)) ≫ f j =
          (_ ≫ pullback.fst (f i) (f j)) ≫ f i
        rw [Category.assoc, Category.assoc, pullback.condition]
      have hc : pairwiseTripleLast f i j k ≫ f k = q := (pairwiseTriple_base_eq f i j k).symm
      rw [comparison_on D _ q _ _ _ _ ha hb, comparison_on D _ q _ _ _ _ hb hc,
        comparison_on D _ q _ _ _ _ ha hc]
      exact D.hom_comp _ _ _ _ ha hb hc })

/-- The chosen transition before any further pullback is unchanged. -/
theorem restrict_overlap (i j : ι) :
    (restrict D).overlap i j = descentOverlapIso D i j := rfl

/-- The local objects are unchanged. -/
theorem restrict_obj (i : ι) : (restrict D).obj i = D.obj i := rfl

/-- Pullback from actual overlaps reconstructs the original comparison
at every test object over the base. -/
theorem restrict_hom {T : C} (q : T ⟶ X) {i j : ι}
    (x : T ⟶ U i) (y : T ⟶ U j) (hx : x ≫ f i = q) (hy : y ≫ f j = q) :
    ((extend F f).obj (restrict D)).hom q x y hx hy = D.hom q x y hx hy :=
  (descentHom_eq_pullbackOverlap D q x y hx hy).symm

end SHIGURE.CoeffPairs
