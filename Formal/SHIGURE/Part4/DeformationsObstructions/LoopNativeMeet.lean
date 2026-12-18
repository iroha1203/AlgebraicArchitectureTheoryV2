import Formal.SHIGURE.Part4.DeformationsObstructions.LoopNativeDiagram
import Formal.SHIGURE.Part4.DoubleDescent.InclusionIntersections

/-! # Common declaration regions in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)

/-- Binary intersection as a region, also when the two pieces coincide. -/
def meet (A B : Region (patches c)) : Region (patches c) :=
  ⟨A.val ∩ B.val, by
    obtain ⟨S,hs,e⟩ := A.property
    obtain ⟨T,_,d⟩ := B.property
    refine ⟨S ∪ T, hs.mono Set.subset_union_left, ?_⟩
    rw [e,d, Set.biInter_union]⟩

/-- The intersection carries the chosen Chapter 10 context. -/
theorem context_meet (A B : Region (patches c)) :
    context c (meet c A B) = (context c A).inter (context c B) := rfl

/-- Full binary overlap of two declaration pieces. -/
abbrev double (i j : c.Index) := meet c (piece (patches c) i) (piece (patches c) j)

/-- Any common subregion maps to the double overlap. -/
theorem common {A : Region (patches c)} {i j : c.Index}
    (hi : A ≤ piece (patches c) i) (hj : A ≤ piece (patches c) j) :
    A ≤ double c i j := Set.subset_inter hi hj

/-- Left projection of the double overlap. -/
theorem left (i j : c.Index) : double c i j ≤ piece (patches c) i := Set.inter_subset_left

/-- Right projection of the double overlap. -/
theorem right (i j : c.Index) : double c i j ≤ piece (patches c) j := Set.inter_subset_right

end Native

end SHIGURE.Banded.Loop
