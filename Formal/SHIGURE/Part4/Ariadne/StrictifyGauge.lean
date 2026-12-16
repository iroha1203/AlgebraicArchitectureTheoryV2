import Formal.SHIGURE.Part4.Ariadne.StrictifyData

/-! # Vertex gauges for strictification in Theorem 11.6

## Implementation notes

Choose a reference piece once per ambient vertex. Independent choices
on the pieces could give different third indices in the cocycle equation.
The relative vertex cochain of each comparison preserves the fixed part.
-/

noncomputable section
namespace SHIGURE.Ariadne.Strictify.Family
open CategoryTheory Quiver Piece
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {J : Type o} {P : Closed K} {U : J → Closed K} {H : Frame K R}
  (T : Family H P U) (c : Closed.Covers U)

/-- Theorem 11.6 uses vertex coverage to compare each piece to the chosen
reference at each vertex, before testing the triple equation. -/
def gauge (i : J) : LocalKernel.C0 P (U i) R := by
  refine ⟨fun x => T.entry i (c.vertices x.val).choose x.val x.property
    (c.vertices x.val).choose_spec, (mem_relative R.A P.vertices _).mpr ?_⟩
  intro x hx
  exact (mem_relative R.A P.vertices _).mp
    (T.link i (c.vertices x.val).choose).hom.vertex.property
    ⟨x.val, x.property, (c.vertices x.val).choose_spec⟩ hx

/-- The triple condition of Theorem 11.6 makes the two gauges on an
overlap differ by the prescribed comparison, with its given orientation. -/
theorem gauge_eq (ht : T.Cocycle) (i j : J) (x : V)
    (hi : x ∈ (U i).vertices) (hj : x ∈ (U j).vertices) :
    (T.gauge c i).val ⟨x, hi⟩ = T.entry i j x hi hj + (T.gauge c j).val ⟨x, hj⟩ :=
  (ht i j (c.vertices x).choose x hi hj (c.vertices x).choose_spec).symm

end SHIGURE.Ariadne.Strictify.Family
