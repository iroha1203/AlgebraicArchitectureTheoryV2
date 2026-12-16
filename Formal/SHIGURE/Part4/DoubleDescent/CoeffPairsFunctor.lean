import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsRestriction

/-! # Restrict descent morphisms to the actual double intersections -/

noncomputable section
namespace SHIGURE.CoeffPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}

/-- Restriction of arrows only uses the compatibility square on each
actual fiber product. -/
def restrictMap {D E : F.DescentData f} (m : D ⟶ E) : restrict D ⟶ restrict E :=
  ofSquares m.hom (fun i j => m.comm _ (pullback.fst (f i) (f j))
    (pullback.snd (f i) (f j)) rfl pullback.condition.symm)

/-- Restricting an arrow leaves every local map intact. -/
theorem restrictMap_app {D E : F.DescentData f} (m : D ⟶ E) (i : ι) :
    ((extend F f).map (restrictMap m)).hom i = m.hom i := rfl

/-- Chartwise equality determines equality of actual descent maps. -/
theorem hom_ext {D E : Data F f} {g h : D ⟶ E}
    (same : ∀ i, ((extend F f).map g).hom i = ((extend F f).map h).hom i) : g = h :=
  (extend F f).map_injective (DescentData.hom_ext same)

/-- Evaluate objects and noninvertible maps at the original overlaps. -/
def evaluate (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}) (f : ∀ i, U i ⟶ X) :
    F.DescentData f ⥤ Data F f where
  obj := restrict
  map := restrictMap
  map_id _ := hom_ext fun _ => rfl
  map_comp _ _ := hom_ext fun _ => rfl

/-- The comparison uses the original restrictions and canonical
identifications, with no choice of inverse equivalence. -/
abbrev comparison (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}) (f : ∀ i, U i ⟶ X) :
    F.obj (.mk (op X)) ⥤ Data F f :=
  F.toDescentData f ⋙ evaluate F f

end SHIGURE.CoeffPairs
