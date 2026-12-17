import Formal.SHIGURE.Part4.Ariadne.ReferenceFaces

/-! # Factoring the actual reference arrow in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

/-- A factorization of one actual reference operation. Commutativity
at the inserted vertex and compatibility with the old transport will
follow from these data. -/
structure Factor (R : Selection p q X) (e : Edge V) where
  /-- The object assigned to the inserted vertex. -/
  middle : E
  /-- The factor leaving the source. -/
  left : X e.1 ⟶ middle
  /-- The factor arriving at the target. -/
  right : middle ⟶ X e.2.1
  /-- The actual reference arrow is recovered in travel order. -/
  comp : left ≫ right = R.base e
  /-- Strong lifting over the composite at the first edge. -/
  strongLeft : Strong (p ⋙ q) left
  /-- Strong lifting over the composite at the second edge. -/
  strongRight : Strong (p ⋙ q) right
  /-- Strong lifting after projection at the first edge. -/
  lowerLeft : Strong q (p.map left)
  /-- Strong lifting after projection at the second edge. -/
  lowerRight : Strong q (p.map right)
  /-- Transport of actual kernel automorphisms along the first edge is invertible. -/
  bijLeft : Function.Bijective (Strong.transport (Strong.first strongLeft lowerLeft))
  /-- Transport of actual kernel automorphisms along the second edge is invertible. -/
  bijRight : Function.Bijective (Strong.transport (Strong.first strongRight lowerRight))

namespace Factor
variable (F : Factor R e)

/-- Theorem 11.12. Commutativity at the new object follows by
surjectivity from the original kernel at the source. -/
theorem comm : IsMulCommutative (Vertical p F.middle) := by
  letI := R.comm e.1
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨x,rfl⟩ := F.bijLeft.surjective a
  obtain ⟨y,rfl⟩ := F.bijLeft.surjective b
  rw [← map_mul, ← map_mul, mul_comm x y]

end Factor

end SHIGURE.Ariadne.Subdivision
