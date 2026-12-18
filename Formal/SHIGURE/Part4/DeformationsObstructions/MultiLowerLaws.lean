import Formal.SHIGURE.Part4.DeformationsObstructions.MultiTripleAdjust

/-! # Recovering the three pair equations from Q₂ in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι] (u v w : Tangent S)

/-- A map to Q₂ with the three indicated directions forces the
correction equations in E, even if the coordinates were chosen independently. -/
theorem lower_laws (g : A →ₐ[k] (tripleTop k).Lower) (x y z : Ambient ι k)
    (h : ∀ i, g (S.val i) =
      (tripleTop k).project (tripleAt (center S) u.val v.val w.val x y z 0 i)) :
    jacobian S x + binary S u v = 0 ∧ jacobian S y + binary S u w = 0 ∧
      jacobian S z + binary S v w = 0 := by
  let q := tripleAt (center S) u.val v.val w.val x y z 0
  have e : (tripleTop k).project.comp (aeval q) = g.comp (aeval S.val) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X,aeval_X]
    exact (h i).symm
  have all (p : S.toExtension.ker) :
      read S (jacobian S x + binary S u v) p = 0 ∧
      read S (jacobian S y + binary S u w) p = 0 ∧
      read S (jacobian S z + binary S v w) p = 0 := by
    have hz : (tripleTop k).project (aeval q p.val) =
        (tripleTop k).project (pack₃ 0 0 0 0 0 0 0 0) := by
      change ((tripleTop k).project.comp (aeval q)) p.val = (tripleTop k).project 0
      rw [e,AlgHom.comp_apply,S.aeval_val_eq_zero p.property,map_zero,map_zero]
    unfold q at hz
    rw [(expands (center S) p.val).three,lower_triple] at hz
    rw [pair_correction,pair_correction,pair_correction]
    exact hz.2.2.2.2
  exact ⟨read_ext S fun p => (all p).1,read_ext S fun p => (all p).2.1,
    read_ext S fun p => (all p).2.2⟩

end SHIGURE.Mixed
