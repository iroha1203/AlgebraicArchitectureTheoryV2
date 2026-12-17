import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeVertex
import Formal.SHIGURE.Part4.Ariadne.ClassifyGroups

/-! # Degree zero under internal edge subdivision (§11.8, Theorem 11.12) -/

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

/-- A stabilizer restricts to an old stabilizer and has zero displacement
on the first segment. These two conditions also suffice. -/
theorem mem_zero_iff (b : (layout e L).C0 F.selection (scope e L h S)) :
    b ∈ (layout e L).H0 F.selection (scope e L h S) ↔
      L.d0 R S (F.vertexScope L h S b).1 = 0 ∧ (F.vertexScope L h S b).2 = 0 := by
  change (layout e L).d0 F.selection (scope e L h S) b = 0 ↔ _
  rw [← (F.edgeScope L h S).injective.eq_iff, F.relative_d0, map_zero]
  exact ⟨fun a => ⟨congrArg Prod.fst a, congrArg Prod.snd a⟩, fun a => Prod.ext a.1 a.2⟩

/-- Restriction identifies the two stabilizer groups. Its inverse transports
the source label to the middle vertex, setting the extra coordinate to zero. -/
def zeroEquiv : (layout e L).H0 F.selection (scope e L h S) ≃+ L.H0 R S where
  toFun b := ⟨(F.vertexScope L h S b.val).1, ((F.mem_zero_iff L h S b.val).mp b.property).1⟩
  invFun a := ⟨(F.vertexScope L h S).symm (a.val, 0), (F.mem_zero_iff L h S _).mpr (by
    rw [AddEquiv.apply_symm_apply]
    exact ⟨a.property, rfl⟩)⟩
  left_inv b := by
    apply Subtype.ext
    apply (F.vertexScope L h S).injective
    change F.vertexScope L h S ((F.vertexScope L h S).symm
      ((F.vertexScope L h S b.val).1, 0)) = F.vertexScope L h S b.val
    rw [AddEquiv.apply_symm_apply]
    exact Prod.ext rfl ((F.mem_zero_iff L h S b.val).mp b.property).2.symm
  right_inv a := Subtype.ext (congrArg Prod.fst
    ((F.vertexScope L h S).apply_symm_apply (a.val, 0)))
  map_add' b c := Subtype.ext (congrArg Prod.fst (map_add (F.vertexScope L h S) b.val c.val))

/-- The representative of the contracted class retains every old vertex label. -/
theorem zeroEquiv_val (b : (layout e L).H0 F.selection (scope e L h S)) :
    (F.zeroEquiv L h S b).val.val = F.restrictVertex b.val.val := rfl

variable {S} {T : Set L.Candidate}

/-- Enlarging the permission set commutes with contraction of stabilizers. -/
theorem zeroEquiv_inc0 (i : S ⊆ T) (b : (layout e L).H0 F.selection (scope e L h S)) :
    (F.zeroEquiv L h T ⟨(layout e L).inc0 F.selection (scope_mono e L h i) b.val, by
      rw [Layout.mem_H0]
      exact ((layout e L).mem_H0 F.selection (scope e L h S) b.val).mp b.property⟩).val =
      L.inc0 R i (F.zeroEquiv L h S b).val := rfl

end Factor

end SHIGURE.Ariadne.Subdivision
