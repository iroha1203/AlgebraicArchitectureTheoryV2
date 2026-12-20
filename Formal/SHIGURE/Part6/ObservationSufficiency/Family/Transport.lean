import Mathlib.CategoryTheory.Equivalence

/-! # Transporting comparisons to specified representatives

## Implementation notes

The inverse in Construction 20.5 must send a marked input to the solution transported
along its mark. A choice of an arbitrary preimage via essential surjectivity would hide
this formula. We use mathlib's data-valued full faithfulness to conjugate comparison
arrows by the given isomorphisms, retaining the stipulated representatives on objects.
This argument applies both to the vertical comparisons and to the two-fiber.
-/

universe u v w z

namespace SHIGURE.SolutionFamily

open CategoryTheory

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{z} D]
  (J : C ⥤ D) (hJ : J.FullyFaithful) (r : D → C) (lift : ∀ x, x ≅ J.obj (r x))

/-- Construction 20.5, map on two-fiber comparisons. The lifts turn an arbitrary
comparison into one between representatives where its preimage is unique. -/
@[simps]
def transportInverse : D ⥤ C where
  obj := r
  map {x y} f := hJ.preimage ((lift x).inv ≫ f ≫ (lift y).hom)
  map_id x := by simp
  map_comp f g := by
    apply hJ.map_injective
    simp

/-- Construction 20.5, categorical comparison with the specified transport
as inverse. The two natural isomorphisms are induced by the lifts themselves. -/
@[simps functor inverse]
def transportEquivalence : C ≌ D where
  functor := J
  inverse := transportInverse J hJ r lift
  unitIso := NatIso.ofComponents
    (fun x => hJ.preimageIso (lift (J.obj x))) (by
      intro x y f
      apply hJ.map_injective
      simp)
  counitIso := NatIso.ofComponents (fun x => (lift x).symm) (by
    intro x y f
    simp)
  functor_unitIso_comp x := by simp

end SHIGURE.SolutionFamily
