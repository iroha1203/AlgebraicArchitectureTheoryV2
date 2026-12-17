import Formal.SHIGURE.Part4.Ariadne.ClassifyRelax
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeDifferential
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeVertex

/-! # Cycle projections in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)

/-- The projection on edges restricts to relative cycles. -/
def edgeCycle : (layout e L).Z1 F.selection (scope e L h S) →+ L.Z1 R S :=
  (((AddMonoidHom.fst _ _).comp (F.edgeScope L h S).toAddMonoidHom).comp
    ((layout e L).Z1 F.selection (scope e L h S)).subtype).codRestrict (L.Z1 R S) fun a => by
      change L.d1 R S (F.edgeScope L h S a.val).1 = 0
      apply (F.faceScope L).injective
      rw [← F.relative_d1, map_zero]
      exact a.property

/-- Project a face cycle using the very same identification that
sends the old defect to the subdivided one. -/
def faceCycle : (layout e L).Z2 F.selection →+ L.Z2 R :=
  ((F.faceScope L).symm.toAddMonoidHom.comp
    ((layout e L).Z2 F.selection).subtype).codRestrict (L.Z2 R) fun a => by
      change L.d2 R ((F.faceScope L).symm a.val) = 0
      apply (F.tripleScope L).injective
      rw [← F.relative_d2, AddEquiv.apply_symm_apply, map_zero]
      exact a.property

/-- Any extra segment value can be used to lift a closed correction. -/
def liftCycle (a : L.Z1 R S) (z : F.Mid) :
    (layout e L).Z1 F.selection (scope e L h S) :=
  ⟨(F.edgeScope L h S).symm (a.val,z), by
    change (layout e L).d1 F.selection _ _ = 0
    rw [F.relative_d1, AddEquiv.apply_symm_apply]
    exact (congrArg (F.faceScope L) (show L.d1 R S a.val = 0 from a.property)).trans
      (map_zero _)⟩

/-- The segment value disappears upon projection to old cycles. -/
theorem edgeCycle_lift (a : L.Z1 R S) (z : F.Mid) :
    F.edgeCycle L h S (F.liftCycle L h S a z) = a :=
  Subtype.ext (congrArg Prod.fst ((F.edgeScope L h S).apply_symm_apply (a.val,z)))

end Factor

end SHIGURE.Ariadne.Subdivision
