import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentForms

/-!
# A nonzero differential in the full cotangent complex of the integers

The variable indexed by zero gives a nonzero differential before passing
to homology. Its name in degree one has to be corrected before it belongs
to the normalized submodule.
-/

namespace SHIGURE.Cotangent
open CategoryTheory Simplicial PolynomialResolution

/-- In degree one a single basis vector can fail the positive-face condition.
Subtracting the basis vector indexed by the zero polynomial gives an actual
normalized chain with nonzero differential. -/
theorem integer_normalization :
    let A := CommAlgCat.of ℤ ℤ
    let x := name A 0 0
    let y := form A 1 (name A 1 x)
    let z := form A 1 (name A 1 0)
    (¬ ∃ b, incl (forms A) 1 b = y) ∧
      ∃ b : (full A).X 1, incl (forms A) 1 b = y - z ∧
        incl (forms A) 0 ((full A).d 1 0 b) = form A 0 x ∧ form A 0 x ≠ 0 := by
  intro A x y z
  letI : Nontrivial A := inferInstanceAs (Nontrivial ℤ)
  have hx : pull A (empty 1) x = 0 := by
    unfold x
    rw [augmentation_eval, evaluate_name]
  have hy : (forms A).δ (1 : Fin 2) y = form A 0 x := by
    unfold y
    rw [second_form, hx]
  have hz : (forms A).δ (1 : Fin 2) z = form A 0 x := by
    unfold z
    rw [second_form, map_zero]
  have hn : form A 0 x ≠ 0 := form_name_ne A 0 0
  constructor
  · intro h
    exact hn (hy.symm.trans ((incl_range (forms A) 0 y).mp h 0))
  · have hm : ∀ i : Fin 1, (forms A).δ i.succ (y - z) = 0 := by
      intro i
      rw [Subsingleton.elim i 0]
      change ((forms A).δ (1 : Fin 2)).hom (y - z) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (hy.trans hz.symm)
    obtain ⟨b, hb⟩ := (incl_range (forms A) 0 _).mpr hm
    refine ⟨b, hb, ?_, hn⟩
    refine (ConcreteCategory.congr_hom (incl_d (forms A) 0) b).trans ?_
    change ((forms A).δ (0 : Fin 2)).hom (incl (forms A) 1 b) = _
    rw [hb, map_sub]
    change (forms A).δ (0 : Fin 2) y - (forms A).δ (0 : Fin 2) z = _
    unfold y z
    rw [first_form, first_form, form_zero, sub_zero]

end SHIGURE.Cotangent
