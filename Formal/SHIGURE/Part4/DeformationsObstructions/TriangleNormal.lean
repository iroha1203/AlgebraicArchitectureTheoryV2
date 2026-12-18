import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleSheaf
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalLaws

/-! # Ideal representatives for the conormal coefficients (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite Conormal
variable {R : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (r : R)
  {X Y : (Opens Point)ᵒᵖ}

/-- The actual conormal sheaf of a constant law. -/
abbrev normal := (((law r).generated J).conormal J).val

/-- The conormal inclusion into the first thickening. -/
abbrev includeNormal := ((law r).extension J (sheaf R)).f.val

/-- Send a multiple of the residual to its section of the conormal sheaf. -/
def send (X : (Opens Point)ᵒᵖ) :
    ((law r).generated J).atObj X →+ (normal r).obj X :=
  ((toSheafify J (((law r).generated J).normalPresheaf J)).app X).hom.comp
    (((law r).generated J).modSquare J X)

/-- The included class is the image of its representative modulo the square. -/
theorem send_apply (x : ((law r).generated J).atObj X) :
    (includeNormal r).app X (send r X x) =
      ((((law r).generated J).square J).project J).app X x.val :=
  ((law r).generated J).iota_apply J ((law r).local_ideals J (sheaf R)).1
    ((law r).local_ideals J (sheaf R)).2 x

/-- The normal class restricts by restricting the representative. -/
theorem send_map (i : X ⟶ Y) (x : ((law r).generated J).atObj X) :
    (normal r).map i (send r X x) = send r Y (((law r).generated J).cutIdeal i x) :=
  (NatTrans.naturality_apply (toSheafify J (((law r).generated J).normalPresheaf J)) i
    (((law r).generated J).modSquare J X x)).symm

end SHIGURE.Triangle
