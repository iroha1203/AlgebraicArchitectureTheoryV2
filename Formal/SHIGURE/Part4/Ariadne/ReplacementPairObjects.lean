import Formal.SHIGURE.Part4.Ariadne.ReplacementPairData

/-! # Unique gluing of permitted objects in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)

/-- In Corollary 11.25 each forbidden edge occurs in a piece. Testing its
operation there recovers the original scope while retaining every lift. -/
private theorem narrow (c : Closed.Covers (Mayer.pieces U W)) (a : Repair H L Set.univ)
    (hU : Regional.Allowed L S (LocalRepair.ofGlobal a U))
    (hW : Regional.Allowed L S (LocalRepair.ofGlobal a W)) :
    ∃ b : Repair H L S, (relax L H S).obj b = a := by
  refine ⟨⟨a.lift, a.op, a.over, a.factor, a.face, a.fixed, ?_⟩, rfl⟩
  intro d hd
  obtain ⟨i, hi⟩ := c.edges d.val
  cases i
  · exact (LocalRepair.ofGlobal_op a W ⟨d.val, hi⟩).symm.trans (hW d hi hd)
  · exact (LocalRepair.ofGlobal_op a U ⟨d.val, hi⟩).symm.trans (hU d hi hd)

/-- The object comparison of Corollary 11.25 is bijective for every scope
on the given closed cover. Strict agreement gives unique unrestricted gluing,
and the two local permission tests suffice to recover the scoped repair. -/
theorem objects (c : Closed.Covers (Mayer.pieces U W)) :
    Function.Bijective (project L H S U W).obj := by
  apply (Function.bijective_iff_existsUnique _).2
  rintro ⟨x, y, hx, hy, hxy⟩
  obtain ⟨a, ⟨rfl, rfl⟩, hu⟩ := Binary.glue_pair L U W c x y hxy
  obtain ⟨b, rfl⟩ := narrow L H S U W c a
    ((allowed L H S U _).mp hx) ((allowed L H S W _).mp hy)
  refine ⟨b, rfl, fun d hd => ?_⟩
  have h := hu ((relax L H S).obj d)
    ⟨congrArg StrictPair.Pair.left hd, congrArg StrictPair.Pair.right hd⟩
  have hop := congrArg Repair.op h
  exact Repair.ext hop

end SHIGURE.Ariadne.Replacement
