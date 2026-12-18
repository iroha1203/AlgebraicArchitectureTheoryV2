import Formal.SHIGURE.Part4.DeformationsObstructions.LoopConjugation

/-! # The fourfold identity in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory
variable {C : Type u} [Groupoid.{v} C] {P Q R S : C}

/-- Both composites reduce to the path through S, R and Q back to P. -/
theorem four (f : Q ⟶ P) (g : R ⟶ Q) (b : S ⟶ R)
    (h : R ⟶ P) (c : S ⟶ Q) (d : S ⟶ P) :
    defect f g h * defect h b d =
      transport f (defect g b c) * defect f c d := by
  apply Aut.ext
  simp only [mul_hom,transport_hom,defect_hom,Category.assoc,IsIso.hom_inv_id_assoc]

/-- Three independent changes of transitions in the original order. -/
theorem changed (f : Q ⟶ P) (g : R ⟶ Q) (h : R ⟶ P)
    (a : Aut P) (b : Aut Q) (d : Aut P) :
    defect (f ≫ a.hom) (g ≫ b.hom) (h ≫ d.hom) =
      a * transport f b * defect f g h * d⁻¹ := by
  apply Aut.ext
  simp only [mul_hom,inverse_hom,transport_hom,defect_hom,IsIso.inv_comp,
    Category.assoc,IsIso.hom_inv_id_assoc]

end SHIGURE.Banded.Loop
