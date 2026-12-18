import Formal.SHIGURE.Part4.DeformationsObstructions.LoopBijection

/-! # The comparison functor of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} [Groupoid.{w} D.G]
open Fixed
namespace View
variable (V : View D) [LinearOrder I] (g : Transitions D) (s : Choices D)

/-- Restriction of actual global morphisms between objects of the
full subcategory, using the chosen local identifications. -/
def functor : Global D ⥤ Fixed g where
  obj x := induced g (s x)
  map {x y} f := V.comparison g (s x) (s y) f.hom
  map_id x := by
    apply Fixed.ext
    intro i
    change component (V.comparison g (s x) (s x) (𝟙 _)) i = 𝟙 _
    rw [comparison_apply,V.id,Category.id_comp,IsIso.inv_hom_id]
  map_comp {x y z} f b := by
    apply Fixed.ext
    intro i
    change component (V.comparison g (s x) (s z) (f.hom ≫ b.hom)) i =
      component (V.comparison g (s x) (s y) f.hom ≫ V.comparison g (s y) (s z) b.hom) i
    rw [component_comp,comparison_apply,comparison_apply,comparison_apply,V.comp]
    simp only [Category.assoc,IsIso.hom_inv_id_assoc]

/-- Descent provides every comparison. -/
theorem full (h : V.Descent) : (V.functor g s).Full where
  map_surjective {x y} f := by
    obtain ⟨a,ha⟩ := (V.bijective g (s x) (s y) h).surjective f
    exact ⟨ObjectProperty.homMk a,ha⟩

/-- The descended comparison is unique. -/
theorem faithful (h : V.Descent) : (V.functor g s).Faithful where
  map_injective {x y} _ _ e :=
    ObjectProperty.hom_ext (locally D) ((V.bijective g (s x) (s y) h).injective e)

end View

end SHIGURE.Banded.Loop
