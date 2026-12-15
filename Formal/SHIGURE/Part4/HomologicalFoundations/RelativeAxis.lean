import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.GridResolution

/-!
# The augmented column of the double resolution (C.1)

## Implementation notes

Augment in the category of towers before specializing to relative forms.
This gives a single naturality argument for all vertical operators and
separates the two changes of coefficients at the edge.
-/

noncomputable section
namespace SHIGURE.Transitivity
open CategoryTheory PolynomialResolution KaehlerDifferential
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

open AlgebraicTopology Opposite Simplicial Grid
/-- The resolution over B on the augmented column. -/
def axisTower : SimplicialObject (Tower A) where
  obj j := pair f 0 (j.unop.len+1)
  map v := pairMap f (OrderHom.id : Fin 0 →o _) v.unop.toOrderHom
  map_id _ := pairMap_id _ _ _
  map_comp v w := (pairMap_comp f (OrderHom.id : Fin 0 →o _) v.unop.toOrderHom
    OrderHom.id w.unop.toOrderHom).symm

/-- The horizontal augmentation as a morphism of vertical simplicial objects. -/
def axisMap (L : Tower A ⥤ ModuleCat.{u} A) :
    (Functor.curry.obj (resolution f ⋙ L)).obj (op ⦋0⦌) ⟶ axisTower f ⋙ L where
  app j := L.map (pairMap f (empty 1) (OrderHom.id : Fin (j.unop.len+1) →o _))
  naturality {j m} v := by
    change L.map (pairMap f (OrderHom.id : Fin 1 →o _) v.unop.toOrderHom) ≫ _ =
      _ ≫ L.map (pairMap f (OrderHom.id : Fin 0 →o _) v.unop.toOrderHom)
    rw [← Functor.map_comp, ← Functor.map_comp, pairMap_comp, pairMap_comp]
    rfl

/-- Applying the alternating face functor to the horizontal augmentation. -/
def axisChainMap (L : Tower A ⥤ ModuleCat.{u} A) :
    ((alternating A).obj (resolution f ⋙ L)).X 0 ⟶ (alternatingFaceMapComplex _).obj
      (axisTower f ⋙ L) :=
  (alternatingFaceMapComplex _).map (axisMap f L)

/-- The edge map on relative forms. -/
def relativeEdge (j : ℕ) := ((axisChainMap f (Tower.relative A)).f j).hom

/-- The edge map commutes with the vertical differential. -/
theorem relativeEdge_v (j : ℕ)
    (x : ((alternating A).obj (resolution f ⋙ Tower.relative A)).cell 0 (j+1)) :
    relativeEdge f j (((alternating A).obj (resolution f ⋙ Tower.relative A)).v 0 j x) =
      (((alternatingFaceMapComplex _).obj (axisTower f ⋙ Tower.relative A)).d (j+1) j)
        (relativeEdge f (j+1) x) :=
  ConcreteCategory.congr_hom ((axisChainMap f (Tower.relative A)).comm (j+1) j).symm x

end SHIGURE.Transitivity
