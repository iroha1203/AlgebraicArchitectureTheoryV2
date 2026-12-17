import Formal.SHIGURE.Part4.Ariadne.SubdivisionFactorRho
import Formal.SHIGURE.Part4.Ariadne.PastingStep
import Formal.SHIGURE.Part4.Ariadne.PastingDifferential

/-! # Oriented face weights under subdivision in Theorem 11.12 -/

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
variable (F : Factor R e)

/-- Each face retains its value in the original target kernel.
Subdivision introduces no additional faces. -/
def faces (K : Cells V) (c : R.C2 K) : F.selection.C2 (shape e K)
  | .inl f => c f
  | .inr f => Empty.elim f

/-- Changing the path indices of a step preserves its signed weight. -/
private theorem weight_reindex (c : R.C2 K) {a b a' b' : Path x y}
    (h : a = a') (h' : b = b') (s : Step K.toFaces a' b') :
    Frame.weight R (K := K) c (Substitute.reindex h h' s) =
      Frame.weight R (K := K) c s := by
  cases h
  cases h'
  rfl

/-- Theorem 11.12. Transport through the substituted suffix preserves
the contribution of either orientation to the second differential. -/
theorem weight_eq (K : Cells V) (c : R.C2 K) {a b : Path x y} (s : Step K.toFaces a b) :
    Frame.weight F.selection (K := shape e K) (F.faces K c) ((insert e).step K (extra e) s) =
      Frame.weight R (K := K) c s := by
  cases s with
  | positive f _ l =>
    rw [Substitute.step_positive, weight_reindex]
    exact F.rho_eq l (c f)
  | negative f _ l =>
    rw [Substitute.step_negative, weight_reindex]
    exact congrArg Neg.neg (F.rho_eq l (c f))

end Factor

end SHIGURE.Ariadne.Subdivision
