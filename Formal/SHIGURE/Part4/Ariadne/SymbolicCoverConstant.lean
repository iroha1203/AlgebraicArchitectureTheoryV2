import Formal.SHIGURE.Part4.Ariadne.SymbolicCoverChart

/-! # Constant systems as local inputs to Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.Symbolic
open Blocks Fiber Assembly CategoryTheory Quiver
universe l o u v w t i j m n s r y
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
  {P : Type y} [AddCommGroup P] [Module k P]

/-- Use a chart with constant defect as a plan over any ambient space. -/
def constant (P : Type y) [AddCommGroup P] [Module k P] (C : Chart k L H) :
    Plan k L R P where
  U := C.U
  O := C.O
  sys := actual k C.lin L C.O C.U H C.fixed
  par := 0
  lift := C.lift

/-- The constant family recovers the primitive block system at
every value, including when the admissible subset is empty. -/
theorem constant_eq (v : P) (C : Chart k L H) :
    atValue (constant P C).sys (constant P C).par v = actual k C.lin L C.O C.U H C.fixed :=
  atValue_eq _ _ _ _ rfl rfl rfl rfl (add_zero _)

/-- A constant chart gives an actual symbolic object over every
parameter as soon as a local repair is given. -/
def constantPoint (v : P) (C : Chart k L H) (a : LocalRepair H L.P C.U) :
    (constant P C).Obj v :=
  (record (constant P C).sys (constant P C).par C.lift v).obj
    ⟨⟨⟨(C.put.obj a).point.1.val, by
      rw [constant_eq]
      exact (C.put.obj a).point.1.property⟩, (C.put.obj a).point.2⟩⟩

/-- Each public edge of the actual repair is read without change. -/
theorem constant_value (v : P) (C : Chart k L H) (a : LocalRepair H L.P C.U) (d : C.U.edges) :
    (constant P C).value v (constantPoint v C a) d = C.value (C.put.obj a) d := rfl

end SHIGURE.Ariadne.Symbolic
