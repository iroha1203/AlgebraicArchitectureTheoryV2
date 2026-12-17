import Formal.SHIGURE.Part4.Ariadne.RelabelData

/-! # Fixed and forbidden edge values in Theorem 11.9 -/

noncomputable section
namespace SHIGURE.Ariadne.Relabel
open Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}
  {C : Comparison H H'} {L : Layout K} {M : Layout K'}
variable (D : Marking C L M) (S : Set L.Candidate)

/-- Unpack the cut to the fixed edges as pointwise vanishing. -/
theorem fixed_iff (R : Selection p q X) (L : Layout K) (h : R.C1) :
    h ∈ L.P.rel1 R ↔ ∀ a ∈ L.P.edges, h a = 0 := by
  change L.P.cut1 R h = 0 ↔ _
  exact ⟨fun w a ha => congrFun w ⟨a, ha⟩, fun w => funext fun a => w a.val a.property⟩

/-- Each named edge passes its zero test on one side precisely
when it does on the other. -/
theorem correction_zero (C : Comparison H H') (h : R.C1) (a : Edge V) :
    corrections C h (C.names.edges a) = 0 ↔ h a = 0 := by
  rw [corrections_apply]
  exact Conjugate.zero R T _ _

/-- Theorem 11.9. Both support constraints are preserved and
reflected, including the case of an empty scope. -/
theorem support (h : R.C1) :
    h ∈ L.C1 R S ↔ corrections C h ∈ M.C1 T (scope D S) := by
  rw [L.mem_C1, M.mem_C1, fixed_iff, fixed_iff, ← C.names.edges.forall_congr_right,
    ← (names D).forall_congr_right]
  apply and_congr
  · exact forall_congr' fun a => by rw [D.edges, correction_zero]
  · exact forall_congr' fun a => by
      rw [mem_scope]
      exact imp_congr_right fun _ => (correction_zero C h a.val).symm

end SHIGURE.Ariadne.Relabel
