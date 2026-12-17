import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassCycles
import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassDescent

/-! # Identification of the obstruction groups in Theorem 11.12 -/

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

/-- Every old face cycle is recovered by transporting its entries
to the new face coordinates. -/
theorem faceCycle_surjective : Function.Surjective (F.faceCycle L) := by
  intro c
  refine ⟨⟨F.faceScope L c.val, ?_⟩, Subtype.ext ((F.faceScope L).symm_apply_apply _)⟩
  change (layout e L).d2 F.selection _ = 0
  rw [F.relative_d2, show L.d2 R c.val = 0 from c.property, map_zero]

/-- Exactness of a face cycle uses no extra edge coordinate.
In particular a witness in the old scope always lifts with first edge zero. -/
theorem faceCycle_exact (a : (layout e L).Z2 F.selection) :
    (∃ b, (layout e L).d1 F.selection (scope e L h S) b = a.val) ↔
      ∃ b, L.d1 R S b = (F.faceCycle L a).val := by
  change _ ↔ ∃ b, L.d1 R S b = (F.faceScope L).symm a.val
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨(F.edgeScope L h S b).1, (F.faceScope L).eq_symm_apply.mpr
      ((F.relative_d1 L h S b).symm.trans hb)⟩
  · rintro ⟨b,hb⟩
    refine ⟨(F.edgeScope L h S).symm (b,0), ?_⟩
    rw [F.relative_d1, AddEquiv.apply_symm_apply]
    exact (F.faceScope L).eq_symm_apply.mp hb

variable (H : Frame K R)

/-- The degree-two comparison in the concrete quotient of (11.5). -/
def twoEquiv :
    (layout e L).H2 (scope e L h S) (F.frame H) ≃+ L.H2 S H :=
  descend ((layout e L).d2_d1 (scope e L h S) (F.frame H)) (L.d2_d1 S H)
    (F.faceCycle L) (F.faceCycle_surjective L) (F.faceCycle_exact L h S)

/-- The comparison retains the specified representative. -/
theorem twoEquiv_class2 (a : (layout e L).Z2 F.selection) :
    F.twoEquiv L h S H ((layout e L).class2 (scope e L h S) (F.frame H) a) =
      L.class2 S H (F.faceCycle L a) := rfl

end Factor

end SHIGURE.Ariadne.Subdivision
