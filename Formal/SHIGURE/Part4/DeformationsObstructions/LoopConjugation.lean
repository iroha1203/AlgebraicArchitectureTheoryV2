import Formal.SHIGURE.Part4.DeformationsObstructions.LoopAutomorphism

/-! # The conjugation identity of Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory
variable {C : Type u} [Groupoid.{v} C] {P Q R S : C}

/-- Translate a product back to arrows. -/
theorem mul_hom (a b : Aut P) : (a * b).hom = b.hom ≫ a.hom := rfl

/-- Inversion agrees with inversion of the underlying arrow. -/
theorem inverse_hom (a : Aut P) : (a⁻¹).hom = inv a.hom := by
  change a.inv = inv a.hom
  simp

/-- Two successive transports differ from the direct transport by
the inner automorphism at the target. -/
theorem conjugation (f : Q ⟶ P) (g : R ⟶ Q) (h : R ⟶ P) (a : Aut R) :
    transport f (transport g a) =
      defect f g h * transport h a * (defect f g h)⁻¹ := by
  apply Aut.ext
  simp only [mul_hom,inverse_hom,transport_hom,defect_hom,IsIso.inv_comp,
    IsIso.inv_inv,Category.assoc,IsIso.hom_inv_id_assoc]

end SHIGURE.Banded.Loop
