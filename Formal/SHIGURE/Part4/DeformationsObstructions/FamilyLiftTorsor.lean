import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.MarkedLiftTransport

/-!
# The action on a semantic fiber in Theorem 12.2

The extension is equipped with the algebra action coming from the
given reduction. Any of the chart comparisons can be used directly,
including the comparisons for realizations and for changes.
-/

noncomputable section
namespace SHIGURE.FamilyLift
universe u v w
variable {k A B R : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R]
  {X : Type v} {Y : Type w} (π : B →ₐ[k] R)
  (r : (A →ₐ[k] R) ≃ Y) (y : Y) (c : Points π r y ≃ X)
  (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥) (hne : Nonempty X)

/-- Retain the same ring map when changing between the two fiber descriptions. -/
def extension :
    letI := (r.symm y).toAlgebra
    SquareZero.Lift A (Algebra.Extension.ofSurjective π hp) ≃ Points π r y := by
  letI := (r.symm y).toAlgebra
  exact
    { toFun := fun g => ⟨g.val, AlgHom.ext g.property⟩
      invFun := fun g => ⟨g.val, fun a => DFunLike.congr_fun g.property a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Transfer of the torsor to all semantic lifts in a nonempty fiber. -/
def action :
    letI := (r.symm y).toAlgebra
    AddTorsor (_root_.Derivation k A (Algebra.Extension.ofSurjective π hp).Cotangent) X := by
  letI := (r.symm y).toAlgebra
  let e := (extension π r y hp).trans c
  exact MarkedLift.transport
    (SquareZero.liftTorsor (E := Algebra.Extension.ofSurjective π hp) h (hne.map e.symm)) e

/-- The translated lift adds the given kernel element on each chart function. -/
theorem action_apply :
    letI := (r.symm y).toAlgebra
    ∀ (d : _root_.Derivation k A (Algebra.Extension.ofSurjective π hp).Cotangent) (x : X) (a : A),
    (c.symm ((action π r y c hp h hne).vadd d x)).val a = (c.symm x).val a +
      (show B from SquareZero.includeCoeff (E := Algebra.Extension.ofSurjective π hp) h (d a)) := by
  letI := (r.symm y).toAlgebra
  intro d x a
  let e := (extension π r y hp).trans c
  have w := MarkedLift.transport_vadd
    (SquareZero.liftTorsor (E := Algebra.Extension.ofSurjective π hp) h (hne.map e.symm)) e d x
  exact congrArg (fun f => f.val a) w

end SHIGURE.FamilyLift
