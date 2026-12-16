import Formal.SHIGURE.Part4.DoubleDescent.InclusionRead
import Mathlib.CategoryTheory.Sites.Descent.DescentData
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Comparison with mathlib descent data on an inclusion cover

## Implementation notes

The strict presentation exposes the Chapter 3 restriction equalities
on carriers. Here the comparison turns the same equalities into
the compositors of the associated pseudofunctor, retaining all maps.
-/

noncomputable section
namespace SHIGURE.Inclusion
open CategoryTheory Opposite Pseudofunctor.LocallyDiscreteOpToCat
universe u v w t
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) {I : Type t} {U : I → C}
  {X : C} (h : ∀ i, U i ≤ X)

/-- Mathlib's category for the given inclusions and the associated pseudofunctor. -/
abbrev Standard := F.toPseudoFunctor'.DescentData (fun i => homOfLE (h i))

/-- Reading the same overlaps as pullbacks in the associated pseudofunctor.
Mathlib's indexing runs from source to target. -/
def standardData (A : Data F U) : Standard F h where
  obj := A.obj
  hom _ _ i j a b _ _ := (A.iso j i (leOfHom b) (leOfHom a)).hom
  hom_self _ _ i a _ := A.unit i (leOfHom a)
  hom_comp _ _ i j l a b c _ _ _ := A.cocycle l j i (leOfHom c) (leOfHom b) (leOfHom a)
  pullHom_hom _ _ r _ _ _ i j a b _ _ ra rb ha hb := by
    subst ra rb
    erw [pullHom, F.toPseudoFunctor'.mapComp'_eq_mapComp a.op.toLoc r.op.toLoc,
      F.toPseudoFunctor'.mapComp'_eq_mapComp b.op.toLoc r.op.toLoc]
    simp only [Functor.toPseudoFunctor'_mapComp, eqToIso.hom, eqToIso.inv, Cat.eqToHom_app]
    exact A.restrict j i (leOfHom b) (leOfHom a) (leOfHom r)

/-- The comparison to mathlib retains all local arrows. -/
def toMathlibDescentData : Data F U ⥤ Standard F h where
  obj := standardData F h
  map f := {
    hom := f.app
    comm := by
      intro V q i j a b ha hb
      exact (f.comm j i (leOfHom b) (leOfHom a)).symm }
  map_id _ := Pseudofunctor.DescentData.hom_ext fun _ => rfl
  map_comp _ _ := Pseudofunctor.DescentData.hom_ext fun _ => rfl

/-- On every common subcontext the standard descent map is exactly the
specified identification with the two indices in source-target order. -/
theorem toMathlibDescentData_hom (A : Data F U) (i j : I) {V : C}
    (hi : V ≤ U i) (hj : V ≤ U j) :
    ((toMathlibDescentData F h).obj A).hom (homOfLE (hi.trans (h i)))
      (homOfLE hj) (homOfLE hi) (Subsingleton.elim _ _) (Subsingleton.elim _ _) =
      (A.iso i j hi hj).hom := rfl

/-- The comparison sends every structure-preserving map to the original
map at each patch, whether invertible or not. -/
theorem toMathlibDescentData_map {A B : Data F U} (f : A ⟶ B) (i : I) :
    ((toMathlibDescentData F h).map f).hom i = f.app i := rfl

end SHIGURE.Inclusion
