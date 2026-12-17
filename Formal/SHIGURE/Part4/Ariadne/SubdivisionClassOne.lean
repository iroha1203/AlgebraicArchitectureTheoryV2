import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassCycles
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassDescent

/-! # Relative cohomology in degree one under subdivision (§11.8, Theorem 11.12) -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)
  (H : Frame K R)

/-- Contraction induces an isomorphism on relative H¹. A primitive of the
contracted cycle lifts by taking the first segment value as the displacement
at the new vertex. -/
def oneEquiv : (layout e L).H1 (scope e L h S) (F.frame H) ≃+ L.H1 S H := by
  refine descend ((layout e L).d1_d0 (scope e L h S) (F.frame H)) (L.d1_d0 S H)
    (F.edgeCycle L h S) ?_ ?_
  · intro a
    exact ⟨F.liftCycle L h S a 0, F.edgeCycle_lift L h S a 0⟩
  · intro a
    change (∃ b, (layout e L).d0 F.selection (scope e L h S) b = a.val) ↔
      ∃ b, L.d0 R S b = (F.edgeScope L h S a.val).1
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨(F.vertexScope L h S b).1, ?_⟩
      rw [← hb, F.relative_d0]
    · rintro ⟨b, hb⟩
      refine ⟨(F.vertexScope L h S).symm (b, (F.edgeScope L h S a.val).2), ?_⟩
      apply (F.edgeScope L h S).injective
      rw [F.relative_d0, AddEquiv.apply_symm_apply]
      exact Prod.ext hb rfl

/-- The isomorphism sends each class to the class of its contracted cycle. -/
theorem oneEquiv_class1 (a : (layout e L).Z1 F.selection (scope e L h S)) :
    F.oneEquiv L h S H ((layout e L).class1 (scope e L h S) (F.frame H) a) =
      L.class1 S H (F.edgeCycle L h S a) := rfl

end Factor

end SHIGURE.Ariadne.Subdivision
