import Formal.SHIGURE.Part4.Ariadne.IntegrateData
import Formal.SHIGURE.Part4.Ariadne.RepairRecovery
import Formal.SHIGURE.Part4.Ariadne.ScopeInclusion

/-! # From the global defect in Theorem 11.6 to actual repairs -/

noncomputable section
namespace SHIGURE.Ariadne.Integrate
open CategoryTheory Quiver Gap
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}

/-- A primitive of the positive defect gives a repair by negating the primitive.
Full permission makes every such relative correction admissible. -/
theorem defect_iff (L : Layout K) (H : Frame K R) (e : L.P.Fixed H) (a : H.Coherent) :
    Connect.defectClass L.P H e a = 0 ↔ Nonempty (Repair H L Set.univ) := by
  rw [Connect.defectClass, cls_zero_iff _ 1, L.P.relative_d H 1]
  constructor
  · rintro ⟨x, hx⟩
    let y : L.P.rel1 R := x.down
    have hy : L.P.rd1 R y = L.P.defect H e := congrArg ULift.down hx
    have hd : R.d1 K y.val = H.delta := congrArg Subtype.val hy
    have hs : -y.val ∈ L.C1 R Set.univ := by
      rw [L.C1_univ R]
      exact (L.P.rel1 R).neg_mem y.property
    refine ⟨Solution.realize ⟨⟨-y.val, hs⟩, ?_⟩⟩
    exact (map_neg (R.d1 K) y.val).trans (congrArg Neg.neg hd)
  · rintro ⟨A⟩
    let y : L.P.rel1 R := ⟨A.solve.h.val, A.solve.h.property.1⟩
    have hy : L.P.rd1 R y = -L.P.defect H e := Subtype.ext A.solve.equation
    have hd : L.P.rd1 R (-y) = L.P.defect H e := by rw [map_neg, hy, neg_neg]
    exact ⟨ULift.up (-y), congrArg ULift.up hd⟩

end SHIGURE.Ariadne.Integrate
