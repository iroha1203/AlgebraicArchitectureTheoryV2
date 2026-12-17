import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairObjects

/-! # Distinct repairs of the same contraction in Theorem 11.12 -/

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
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- For every old repair, a nonzero first segment value produces
a different actual repair than the zero section. Contracting alone
is not an isomorphism of groupoids in this case. -/
theorem distinct_repairs (A : Repair H L S) (a : F.Mid) (ha : a ≠ 0) :
    let P := F.repairPair L h S H
    ∃ U V, U ≠ V ∧ (P U).1 = A ∧ (P V).1 = A := by
  intro P
  refine ⟨P.symm (A, ⟨a⟩), P.symm (A, ⟨0⟩), fun he => ha ?_,
    congrArg Prod.fst (P.apply_symm_apply _), congrArg Prod.fst (P.apply_symm_apply _)⟩
  exact congrArg (fun p => p.2.as) (P.symm.injective he)

end Factor

end SHIGURE.Ariadne.Subdivision
