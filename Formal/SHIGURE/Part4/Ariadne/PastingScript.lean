import Formal.SHIGURE.Part4.Ariadne.PastingNegative

/-! # Actual pasting of comparisons and the signed sum in Construction 11.2

## Implementation notes

Multiply the last automorphism on the left in the vertical group, since
the last comparison is applied last. The two functions are independent:
the automorphism is formed from the specified comparisons, whereas the
sum is defined on any face cochain, before specializing to the defect.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Frame
variable {K : Cells V} {R : Selection p q X} (H : Frame K R)

variable {a : Path x y}

/-- The actual comparison induced by all steps of a script. -/
def paste : ∀ {b : Path x y}, Script K.toFaces a b → Vertical (p ⋙ q) (X y)
  | _, @Path.nil _ .(K.toFaces.steps x y) _ => 1
  | _, @Path.cons _ .(K.toFaces.steps x y) _ _ _ c e => H.move e * paste c

/-- The signed sum of a face cochain over a script. -/
def total (R : Selection p q X) {K : Cells V} (d : ∀ f : K.F, R.A (K.tgt f)) :
    ∀ {b : Path x y}, Script K.toFaces a b → R.A y
  | _, @Path.nil _ .(K.toFaces.steps x y) _ => 0
  | _, @Path.cons _ .(K.toFaces.steps x y) _ _ _ c e => total R (K := K) d c + weight R (K := K) d e

/-- The exact discrepancy along the whole script, before imposing
any equality of three-cell comparisons. -/
theorem paste_spec {b : Path x y} (c : Script K.toFaces a b) :
    R.path a ≫ arrow (H.paste c) = R.path b ≫ R.act (total R (K := K) H.delta c) := by
  induction c with
  | nil => rfl
  | cons c e ih =>
    rw [paste, arrow_mul, ← Category.assoc, ih, Category.assoc, H.move_central,
      ← Category.assoc, H.move_spec, Category.assoc, total, R.act_add]

/-- The three-cell assumption of Setting 11.1 on the actual comparisons. -/
def Coherent : Prop := ∀ g : K.G, H.paste (K.upper g) = H.paste (K.lower g)

end Frame
end SHIGURE.Ariadne
