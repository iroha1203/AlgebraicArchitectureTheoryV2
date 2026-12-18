import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleCompose
import Formal.SHIGURE.Part4.DeformationsObstructions.TriangleLaw

/-! # From a pointwise multiple to a locally constant multiplier (Example 12.14)

## Implementation notes

Choose one multiplier per value, rather than per point of the source.
Composing with this single function preserves local constancy even
when the open has several components and the residual is a zero divisor.
-/

noncomputable section
namespace SHIGURE.Triangle
open CategoryTheory CategoryTheory.Limits
universe u v w t
open TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  [CommRing S] [TopologicalSpace S] [DiscreteTopology S] {A B : Opens Point}
open Conormal

/-- Choose a multiplier on the discrete set of values, including a
default on the values outside the ideal. -/
def multiplier (r y : R) : R := by
  classical
  exact if h : ∃ x, x * r = y then h.choose else 0

omit [TopologicalSpace R] [DiscreteTopology R] in
/-- On multiples the chosen coefficient recovers the original value. -/
theorem multiplier_mul (r y : R) (h : y ∈ Ideal.span ({r} : Set R)) :
    multiplier r y * r = y := by
  have t := Ideal.mem_span_singleton'.mp h
  rw [multiplier,dif_pos t]
  exact t.choose_spec

/-- Membership in the span of the constant section is pointwise. -/
theorem span_iff (r : R) (f : (sections R).obj (op A)) :
    f ∈ (law r).span.atObj (op A) ↔ ∀ x : A, eval x f ∈ Ideal.span ({r} : Set R) := by
  change f ∈ Ideal.span {const A r} ↔ _
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨g,rfl⟩ x
    rw [map_mul,eval_const]
    exact Ideal.mem_span_singleton'.mpr ⟨_,rfl⟩
  · intro h
    refine ⟨post (multiplier r) f, ext fun x => ?_⟩
    change eval x (_ * _) = eval x f
    rw [map_mul,post_eval,eval_const,multiplier_mul _ _ (h x)]

end SHIGURE.Triangle
