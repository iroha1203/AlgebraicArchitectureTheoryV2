import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSheaf
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleNerve
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalCriterion

/-! # The vanishing image in Example 12.14 -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite Conormal SiteCech SiteCech.Kernel
variable {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
variable (r : R)

/-- A representative on any open also represents a first-order lift. -/
theorem onto (X : (Opens Point)ᵒᵖ) :
    Function.Surjective (((law r).pi J (sheaf R)).app X) := by
  intro s
  obtain ⟨f,h⟩ := representatives r X s
  exact ⟨_,(((law r).generated J).triangle_apply J
    ((law r).local_ideals J (sheaf R)).1 f).trans h⟩

/-- The fiber over every global section is nonempty. -/
theorem lifts (s : (((law r).generated J).quotient J).obj (op W)) :
    Nonempty (Fiber (additiveMap ((law r).pi J (sheaf R))) (W := W) s) := by
  obtain ⟨z,h⟩ := onto r (op W) s
  exact ⟨z,h⟩

/-- Every global section belongs to the domain of the connecting homomorphism. -/
theorem domain : liftable U (additiveMap ((law r).pi J (sheaf R))) = ⊤ := by
  apply eq_top_iff.mpr
  intro s _
  obtain ⟨z⟩ := lifts r s
  refine ⟨localize _ z.val,?_⟩
  rw [SiteCech.Kernel.push_localize,z.property]

/-- The full connecting homomorphism for the given cover is zero. -/
theorem connecting_zero : (law r).connecting J (sheaf R) nerve = 0 := by
  apply AddMonoidHom.ext
  intro s
  exact ((law r).criterion J (sheaf R) nerve covers s).mpr (onto r (op W) s.val)

end SHIGURE.Triangle
