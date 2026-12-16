import Formal.SHIGURE.Part4.Ariadne.IntegrateDefect
import Formal.SHIGURE.Part4.Ariadne.IntegrateIndependence
import Formal.SHIGURE.Part4.Ariadne.IntegrateChoice

/-! # The global repair criterion of Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Integrate
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect Omega
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}
variable (L : Layout K) (A : LocalRepair H L.P U) (B : LocalRepair H L.P W)
  (c : Closed.Covers (pieces U W))

include c in
/-- The quotient obstruction vanishes precisely when an actual global repair exists. -/
theorem repair_iff :
    obstruction A B = 0 ↔ Nonempty (Repair H L Set.univ) := by
  obtain ⟨e, a⟩ := conditions A B c
  exact (zero_iff A B c e a).trans (defect_iff L H e a)

include c in
/-- Equivalently one may change the two local repairs and then identify them. -/
theorem reselect_iff :
    obstruction A B = 0 ↔ ∃ (A' : LocalRepair H L.P U) (B' : LocalRepair H L.P W),
      Nonempty (A'.restrict (U.inter_left W) ⟶ B'.restrict (U.inter_right W)) :=
  (repair_iff L A B c).trans (choose_iff L H U W c).symm

include c in
/-- The replacement pair may even be chosen with strict agreement. -/
theorem strict_iff :
    obstruction A B = 0 ↔ ∃ (A' : LocalRepair H L.P U) (B' : LocalRepair H L.P W),
      A'.restrict (U.inter_left W) = B'.restrict (U.inter_right W) := by
  constructor
  · intro h
    obtain ⟨D⟩ := (repair_iff L A B c).mp h
    exact ⟨LocalRepair.ofGlobal D U, LocalRepair.ofGlobal D W, Binary.agree D U W⟩
  · rintro ⟨A', B', h⟩
    exact (reselect_iff L A B c).mpr ⟨A', B', ⟨eqToHom h⟩⟩

end SHIGURE.Ariadne.Integrate
