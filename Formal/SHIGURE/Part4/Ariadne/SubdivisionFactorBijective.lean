import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorFamily
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorTransport

/-! # Bijective kernel transport after subdivision in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

/-- Transfer bijectivity to the edge coordinates of (11.1) by identifying
the reference arrow. The strong lifting proofs agree by proof irrelevance. -/
private theorem edge_bijective_of_base_eq (R : Selection p q X) (a : Edge V)
    {f : X a.1 ⟶ X a.2.1} (h : R.base a = f) (hf : Strong p f)
    (hb : Function.Bijective (Strong.transport hf)) :
    Function.Bijective (R.edgeRho a) := by
  subst f
  exact (edge_bijective_iff R a).mpr hb

namespace Factor
variable (F : Factor R e)

/-- Theorem 11.12 preserves the edge hypothesis of Setting 11.1.
Surviving edges use the old frame and the two new edges use the
kernel isomorphisms of the specified factors. -/
theorem bijective (H : Frame K R) (a : Edge (Node e)) :
    Function.Bijective (F.selection.edgeRho a) := by
  rcases cases_edge e a with ⟨b, rfl⟩ | rfl | rfl
  · exact edge_bijective_of_base_eq F.selection (keep e b) (F.base_keep b)
      (Strong.first (R.base_strong b.val) (R.base_projected b.val))
      ((edge_bijective_iff R b.val).mp (H.bijective b.val))
  · exact edge_bijective_of_base_eq F.selection (first e) F.base_first
      (Strong.first F.strongLeft F.lowerLeft) F.bijLeft
  · exact edge_bijective_of_base_eq F.selection (second e) F.base_second
      (Strong.first F.strongRight F.lowerRight) F.bijRight

end Factor

end SHIGURE.Ariadne.Subdivision
