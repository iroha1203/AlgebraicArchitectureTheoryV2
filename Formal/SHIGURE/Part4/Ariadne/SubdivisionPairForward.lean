import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairObjects

/-! # Contraction with the first correction in Theorem 11.12

## Implementation notes

The two projections of the translation equation give the old arrow
and the change in the first correction. Keeping this correction on
objects recovers the middle component even when the old arrow alone
does not determine the endpoints upstairs.
-/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- Express the target of a translation in the two coordinates of `edgeScope`. -/
private theorem pair_target {A B : Solution (F.frame H) (layout e L) (scope e L h S)}
    (f : Translation A B) :
    F.edgeScope L h S B.h = F.edgeScope L h S A.h +
      (L.d0 R S (F.vertexScope L h S f.b).1, (F.vertexScope L h S f.b).2) := by
  rw [f.target, map_add, F.relative_d0 L h S]

/-- Restrict the translation to the old vertices of the contracted solutions. -/
private def contractTranslation {A B : Solution (F.frame H) (layout e L) (scope e L h S)}
    (f : Translation A B) :
    Translation (F.solutionPair L h S H A).1 (F.solutionPair L h S H B).1 where
  b := (F.vertexScope L h S f.b).1
  target := congrArg Prod.fst (F.pair_target L h S H f)

/-- Theorem 11.12. Contract actual repairs while recording the first
correction as an object of the pair groupoid. -/
def pairForward : Repair (F.frame H) (layout e L) (scope e L h S) ⥤
    Repair H L S × Codiscrete F.Mid where
  obj := F.repairPair L h S H
  map f := ((F.contractTranslation L h S H f.translate).realize, ⟨⟩)
  map_id _ := Prod.hom_ext (Reident.ext fun _ => rfl) rfl
  map_comp _ _ := Prod.hom_ext (Reident.ext fun _ => rfl) rfl

variable {A B : Repair (F.frame H) (layout e L) (scope e L h S)}

/-- The first projection of `pairForward` retains every old automorphism. -/
theorem pairForward_app (f : A ⟶ B) (x : V) :
    ((F.pairForward L h S H).map f).1.app x = f.app (Node.old x) := rfl

/-- Theorem 11.12. For fixed endpoints the source label and the two
first corrections determine the entire middle label. -/
theorem middle_label (f : A ⟶ B) :
    f.vertex Node.mid = (F.repairPair L h S H B).2.as - (F.repairPair L h S H A).2.as +
      F.rhoLeft (f.vertex (Node.old e.1)) := by
  apply sub_eq_iff_eq_add.mp
  symm
  apply sub_eq_iff_eq_add'.mpr
  exact congrArg Prod.snd (F.pair_target L h S H f.translate)

end Factor

end SHIGURE.Ariadne.Subdivision
