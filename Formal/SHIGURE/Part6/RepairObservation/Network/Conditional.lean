import Formal.SHIGURE.Part6.RepairObservation.Network.Equivalence
import Formal.SHIGURE.Part4.Ariadne.CarriedGamma
import Formal.SHIGURE.Part4.Ariadne.CarriedOps

/-! # The conditional family of Construction 8.8 for equation (21.1)

## Implementation notes

Use Proposition 11.5a's conditional fiber itself. Its source is the
empty active model and the evaluation condition is the whole singleton.
The rule tests both fixed and forbidden edges. Forgetting the two unique
witnesses and reading the origins of the regular actions gives the
linear coordinates. This route retains the chosen change of origin
when the identification is displayed in transported coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne.InputFamily
open CategoryTheory Quiver
universe o a u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  {P : Type a} (F : InputFamily P K p q X) (L : Layout K)
  (k : Type o) [Field k] [AddCommGroup P] [Module k P]
  [∀ x, Module k ((F.op 0).A x)]
  (lin : ∀ (e : Edge V) (r : k) (b : (F.op 0).A e.1),
    (F.op 0).edgeRho e (r • b) = r • (F.op 0).edgeRho e b)
  (same : ∀ (v : P) (e : Edge V) (b : (F.op 0).A e.1),
    (F.op v).edgeRho e b = (F.op 0).edgeRho e b)
  (C : P →ₗ[k] (F.op 0).C2 K)
  (fixed : ∀ v, L.P.Fixed (F.frame v))
  (aff : ∀ v, (F.frame v).delta = (F.frame 0).delta + C v)
  (S : Set L.Candidate) (v : P)
open Freeze EquationAction
open ActionRule ActionData
attribute [local instance] ActionRule.output

local notation "Ω" => F.Solutions L k lin C fixed aff S v
variable {W : Type*}

/-- Proposition 21.2, last paragraph. The strict fiber uses `w = ()`.
For arbitrary recorded identifications the zero vertex cochain supplies
a representative, retaining all other choices as objects of the fiber. -/
def conditional (w : W) : ActionRule.Family (F.frame v) L S W ≌ Ω := by
  letI := forgetWitnesses_isEquivalence (F.frame v) L S W
  letI := ActionRule.solve_isEquivalence (F.frame v) L S w
  exact ((forgetWitnesses (F.frame v) L S W).asEquivalence.trans
    (ActionRule.solve (F.frame v) L S W).asEquivalence).trans
      (F.nativeEquivalence L k lin same C fixed aff S v).symm

local notation "Ψ" => F.conditional L k lin same C fixed aff S v

/-- The strict identification recovers the exact numerical correction at
every edge by evaluation at the origin of its source kernel. -/
theorem strict_read (a : ActionRule.Family (F.frame v) L S Unit) (e : Edge V) :
    (EquationAction.value ((Ψ ()).functor.obj a)).val e = a.fst.fst.obj.op e 0 := rfl

/-- Reconstruct every equivariant function, including its values away
from zero, from the recovered solution of (21.1). -/
theorem conditional_restore (w : W) (a : ActionRule.Family (F.frame v) L S W)
    (e : Edge V) (x : (F.op v).A e.1) :
    a.fst.fst.obj.op e x =
      (F.op v).edgeRho e x +
        (show (F.op v).A e.2.1 from (EquationAction.value ((Ψ w).functor.obj a)).val e) :=
  (regular_equivariant_iff (F.op v) _).mp (accepted a.fst.fst).equivariant e x

/-- Each arrow is read at zero with every vertex component retained. -/
theorem conditional_label (w : W) {a b : ActionRule.Family (F.frame v) L S W}
    (f : a ⟶ b) (x : V) :
    (label ((Ψ w).functor.map f)).val x = f.fst.fst.hom.raw.app x 0 := rfl

/-- Passing from the conditional fiber to (21.1) and then to repairs
gives precisely the physical recovery of Proposition 11.5a. -/
theorem conditional_toRepairs (w : W) :
    (Ψ w).functor ⋙ (F.equivalence L k lin same C fixed aff S v).functor =
      (toRepairs (F.frame v) L S w).functor := by
  change (forgetWitnesses (F.frame v) L S W ⋙ ActionRule.solve (F.frame v) L S W) ⋙
    (F.readNative L k lin same C fixed aff S v ⋙ F.native L k lin same C fixed aff S v) ⋙
      realizeFunctor (F.frame v) L S = _
  rw [F.read_native, CategoryTheory.Functor.id_comp]
  rfl

/-- Undo the recorded displacement in the displayed edge equation. -/
theorem recorded_edge (a : Carried.Recorded (F.frame v) L S) :
    (EquationAction.value ((Ψ (0 : (F.op v).C0)).functor.obj a)).val =
      read (F.op v) (Carried.displayed a) - (F.op v).d0 (Carried.shift a) :=
  Carried.read_original a

/-- The recorded origins recover the full vertex comparison
`b = γ - t' + t`, even when its differential is zero. -/
theorem recorded_label {a b : Carried.Recorded (F.frame v) L S} (f : a ⟶ b) (x : V) :
    (label ((Ψ (0 : (F.op v).C0)).functor.map f)).val x =
      Carried.gamma f x 0 - Carried.shift b x + Carried.shift a x :=
  Carried.recover_offset f x

end SHIGURE.Ariadne.InputFamily
