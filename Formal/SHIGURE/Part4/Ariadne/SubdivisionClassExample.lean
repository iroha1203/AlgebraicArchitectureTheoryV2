import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassCycles

/-! # Nonzero cycles lost by subdivision contraction in Theorem 11.12 -/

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

/-- With any nontrivial middle kernel and in every permission set,
a nonzero cycle can project to zero. Thus contraction on cycles
itself cannot replace the assertion on the quotient in degree one. -/
theorem lost_cycle (z : F.Mid) (hz : z ≠ 0) :
    F.liftCycle L h S 0 z ≠ 0 ∧ F.edgeCycle L h S (F.liftCycle L h S 0 z) = 0 := by
  refine ⟨fun he => hz ?_, F.edgeCycle_lift L h S 0 z⟩
  have ht := congrArg Subtype.val he
  change (F.edgeScope L h S).symm (0,z) = 0 at ht
  exact congrArg Prod.snd ((F.edgeScope L h S).apply_symm_apply (0,z) |>.symm.trans
    ((congrArg (F.edgeScope L h S) ht).trans (map_zero _)))

end Factor

end SHIGURE.Ariadne.Subdivision
