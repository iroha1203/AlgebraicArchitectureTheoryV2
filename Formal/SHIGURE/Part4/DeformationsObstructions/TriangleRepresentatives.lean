import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleNormal
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSquare

/-! # Surjectivity and kernel of ideal representatives (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite Conormal
variable {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (r : R)
  {X Y : (Opens Point)ᵒᵖ}

/-- The given inclusion is injective on sections of every open. -/
theorem inclusion_injective (X : (Opens Point)ᵒᵖ) :
    Function.Injective ((includeNormal r).app X) :=
  ((law r).generated J).iota_injective J ((law r).local_ideals J (sheaf R)).1
    ((law r).local_ideals J (sheaf R)).2 X

/-- The first thickening has actual representatives on the whole chosen open. -/
theorem thick_onto (X : (Opens Point)ᵒᵖ) :
    Function.Surjective (((((law r).generated J).square J).project J).app X) := by
  rw [square_eq]
  exact representatives (r * r) X

/-- The class vanishes precisely for a multiple in the square ideal. -/
theorem send_zero (x : ((law r).generated J).atObj X) :
    send r X x = 0 ↔ x.val ∈ (((law r).generated J).square J).atObj X := by
  rw [← (inclusion_injective r X).eq_iff,send_apply,map_zero]
  exact (((law r).generated J).square J).project_zero J
    ((law r).local_ideals J (sheaf R)).2 x.val

/-- All conormal sections on this site are represented by actual ideal sections. -/
theorem send_onto (X : (Opens Point)ᵒᵖ) : Function.Surjective (send r X) := by
  intro z
  obtain ⟨f,h⟩ := thick_onto r X ((includeNormal r).app X z)
  have a : ((law r).generated J).Local J := ((law r).local_ideals J (sheaf R)).1
  have e := (((law r).generated J).image_iff J a
    ((law r).local_ideals J (sheaf R)).2 _).mpr ⟨z,h.symm⟩
  rw [Ideals.triangle_apply] at e
  refine ⟨⟨f,(((law r).generated J).project_zero J a f).mp e⟩,inclusion_injective r X ?_⟩
  rw [send_apply]
  exact h

end SHIGURE.Triangle
