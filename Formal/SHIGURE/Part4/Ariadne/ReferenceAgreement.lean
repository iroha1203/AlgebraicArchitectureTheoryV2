import Formal.SHIGURE.Part4.Ariadne.ReferenceDefect

/-! # Agreement of face transports in Construction 11.2

## Implementation notes

Moving a kernel element past the comparison uses the centralization
hypothesis. Moving it past the defect uses commutativity in the
smaller group. The face can have nonzero defect throughout this argument.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

/-- Two kernel actions commute, without a condition on the other
automorphisms of the upper fiber. -/
theorem Selection.act_comm (R : Selection p q X) (a b : R.A x) :
    R.act a ≫ R.act b = R.act b ≫ R.act a := by
  rw [← R.act_add, add_comm, R.act_add]

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

include H
/-- Both routes around every face transport all coordinates identically. -/
theorem rho_face (f : K.F) : R.rho (K.left f) = R.rho (K.right f) := by
  apply AddMonoidHom.ext
  intro a
  apply R.rho_unique (K.right f)
  apply (cancel_mono ((R.vertical (H.delta f)).val.hom)).mp
  change (R.path (K.right f) ≫ R.act (R.rho (K.left f) a)) ≫ R.act (H.delta f) =
    (R.act a ≫ R.path (K.right f)) ≫ R.act (H.delta f)
  rw [Category.assoc, R.act_comm, ← Category.assoc, ← H.delta_spec,
    Category.assoc, ← H.central, ← Category.assoc, R.rho_spec, Category.assoc,
    Category.assoc, ← H.delta_spec]

/-- Prefix and suffix are retained when comparing the two transports. -/
theorem rho_context (f : K.F) (a : Path x (K.src f)) (b : Path (K.tgt f) y) :
    R.rho ((a.comp (K.left f)).comp b) = R.rho ((a.comp (K.right f)).comp b) := by
  apply AddMonoidHom.ext
  intro c
  rw [R.rho_comp, R.rho_comp, H.rho_face, R.rho_comp, R.rho_comp]

/-- Both orientations preserve transport. -/
theorem rho_step {a b : Path x y} (e : Step K.toFaces a b) : R.rho a = R.rho b := by
  cases e with
  | positive f p q => exact H.rho_context f p q
  | negative f p q => exact (H.rho_context f p q).symm

/-- All intermediate paths in a rewrite sequence give the same transport. -/
theorem rho_script {a b : Path x y} (c : Script K.toFaces a b) : R.rho a = R.rho b := by
  induction c with
  | nil => rfl
  | cons _ e ih => exact ih.trans (H.rho_step e)

end Frame
end SHIGURE.Ariadne
