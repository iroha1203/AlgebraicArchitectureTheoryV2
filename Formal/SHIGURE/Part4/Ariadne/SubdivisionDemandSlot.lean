import Formal.SHIGURE.Part4.Ariadne.SubdivisionDemandQuotient

/-! # Single candidate columns in §11.8, Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}

namespace Factor
universe o
variable (F : Factor R e) (k : Type o) [Field k] [∀ x, Module k (R.A x)]
variable (lin : ∀ (d : Edge V) (r : k) (a : R.A d.1),
    R.edgeRho d (r • a) = r • R.edgeRho d a)
variable (L : Layout K) (h : e ∈ L.always)

/-- Theorem 11.12. Since the split edge is always allowed, the insertion
of a candidate places zero on both segments and survives contraction. -/
theorem contract_slot (d : L.Candidate) (a : R.A d.val.2.1) :
    F.contractEdges k lin L h (Demand.slot k (layout e L) F.selection (candidate e L h d) a) =
      Demand.slot k L R d a := by
  let y := (Demand.slot k (layout e L) F.selection (candidate e L h d) a).val
  have off (t : Edge (Node e)) (ht : project e t ≠ d.val) : y t = 0 :=
    Demand.slot_other k (layout e L) F.selection (candidate e L h d) a t
      (fun g => ht (congrArg (project e) g))
  apply Subtype.ext
  change F.collapse y = (Demand.slot k L R d a).val
  funext b
  by_cases hd : b = d.val
  · subst b
    exact (F.collapse_keep y (remaining e L h d)).trans
      ((Demand.slot_self k (layout e L) F.selection (candidate e L h d) a).trans
        (Demand.slot_self k L R d a).symm)
  rw [Demand.slot_other k L R d a b hd]
  by_cases he : b = e
  · subst b
    rw [F.collapse_pair, off (first e) hd, off (second e) hd, map_zero, add_zero]
  · exact (F.collapse_keep y ⟨b, he⟩).trans (off (keep e ⟨b, he⟩) hd)

/-- Apply the differential square of Theorem 11.12 to the single
insertion defining the candidate block of Theorem 11.8. -/
theorem face_contribution (d : L.Candidate) (a : R.A d.val.2.1) :
    F.faceLine k L (Demand.contribution k L R lin d a) =
      Demand.contribution k (layout e L) F.selection (F.linear k lin) (candidate e L h d) a := by
  have eq := F.contract_square k lin L h
    (Demand.slot k (layout e L) F.selection (candidate e L h d) a)
  rw [F.contract_slot] at eq
  exact eq.symm

/-- Theorem 11.12. Passing the individual column through the common
cokernel identifies each candidate map of Theorem 11.8 at every input. -/
theorem quotient_candidate (d : L.Candidate) (a : R.A d.val.2.1) :
    F.quotientLine k lin L h (Demand.B k L R lin d a) =
      Demand.B k (layout e L) F.selection (F.linear k lin) (candidate e L h d) a :=
  (F.quotient_project k lin L h (Demand.contribution k L R lin d a)).trans
    (congrArg (Demand.project k (layout e L) F.selection (F.linear k lin))
      (F.face_contribution k lin L h d a))

end Factor

end SHIGURE.Ariadne.Subdivision
