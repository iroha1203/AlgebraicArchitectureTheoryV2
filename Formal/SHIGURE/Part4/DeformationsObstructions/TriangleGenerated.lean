import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleMultiplier
import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalGenerated

/-! # Computing the ideal sheaf on arbitrary opens (Example 12.14) -/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}
open Conormal

/-- Local generation by a constant law is pointwise membership. -/
theorem generated_iff (r : R) (f : (sections R).obj (op A)) :
    f ∈ ((law r).generated J).atObj (op A) ↔
      ∀ x : A, eval x f ∈ Ideal.span ({r} : Set R) := by
  constructor
  · intro h x
    obtain ⟨B,i,g,a⟩ := ((law r).span.close_iff J _).mp h x.val x.property
    exact (span_iff r _).mp (((law r).span.locus_iff f i).mp g) ⟨x.val,a⟩
  · intro h
    exact (law r).span.le_close J _ ((span_iff r _).mpr h)

/-- In this example the section ideal is principal before as well as
after imposing locality. -/
theorem generated_eq (r : R) (A : Opens Point) :
    ((law r).generated J).atObj (op A) = Ideal.span {const A r} :=
  SetLike.ext fun f => (generated_iff r f).trans (span_iff r f).symm

end SHIGURE.Triangle
