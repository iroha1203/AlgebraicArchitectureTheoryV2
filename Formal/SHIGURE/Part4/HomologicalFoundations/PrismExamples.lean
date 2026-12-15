import Formal.SHIGURE.Part4.HomologicalFoundations.PrismHorizontal

/-! # Collision of labels in every positive layer (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- Coefficient elements inject into any positive polynomial stage. -/
theorem coefficient_injective (B : CommAlgCat.{u} k) (j : ℕ) :
    Function.Injective (algebraMap k (stage B (j+1))) :=
  MvPolynomial.C_injective _ _

/-- Each horizontal augmentation is split surjective, but with at least
one polynomial layer it identifies the name of zero with zero on coefficients. -/
theorem label_collision [Nontrivial k] (j n : ℕ) :
    Function.Surjective (labelAug f (j+1) n) ∧ ¬ Function.Injective (labelAug f (j+1) n) := by
  refine ⟨fun y => ⟨_, (horizontalRetraction f (j+1)).split n y⟩, ?_⟩
  intro hi
  have he : pull B (empty (n+1)) (name B n 0) = pull B (empty (n+1)) 0 := by
    rw [Cotangent.augment_name, map_zero, map_zero]
  apply name_zero_ne B n
  apply coefficient_injective (target f (n+1)) j
  apply hi
  change horizontal f (empty (n+1)) (j+1) ((pair f (n+1) (j+1)).base (name B n 0)) =
    horizontal f (empty (n+1)) (j+1) ((pair f (n+1) (j+1)).base 0)
  rw [horizontal_base, horizontal_base, he]

/-- Even a succession of prisms cannot change the augmentation at a vertex. -/
theorem path_vertex {j : ℕ} {F G : ∀ n, labels f j n → labels f j n}
    (p : Path (labelFace f j) F G) (x : labels f j 0) :
    labelAug f j 0 (F 0 x) = labelAug f j 0 (G 0 x) := by
  induction p with
  | refl => rfl
  | tail _ he ih =>
    obtain ⟨q⟩ := he
    let r := horizontalRetraction f j
    refine ih.trans ?_
    rw [← q.start, ← q.finish, r.aug 0 0 (by omega), r.aug 0 1 (by omega)]

/-- For a nonzero target, the identity on the actual initial labels
cannot contract to the constant zero map. -/
theorem no_path_zero [Nontrivial A] :
    ¬ Path (labelFace f 0) (fun _ => id) (fun _ _ => 0) := by
  intro p
  exact one_ne_zero (α := A) (path_vertex f p 1)

/-- On the same initial labels, replacing the augmentation by zero
precludes every possible section when the target is nonzero. -/
theorem no_retraction_zero [Nontrivial A] :
    IsEmpty (Retraction (labelFace f 0) (Y := A) (fun _ _ => 0)) :=
  ⟨fun r => zero_ne_one (α := A) (r.split 0 1)⟩

/-- Merging two labels before squaring coefficients gives linear coefficient four.
Squaring first gives two, ruling out unrestricted commutation in the prism of C.1. -/
theorem coeffMap_square_ne_poly :
    coeffMap (fun z : ℤ => z * z) (zero_mul 0)
        (poly (RingHom.id ℤ) (fun _ : Bool => ()) (MvPolynomial.X false + MvPolynomial.X true)) ≠
      poly (RingHom.id ℤ) (fun _ : Bool => ())
        (coeffMap (fun z : ℤ => z * z) (zero_mul 0) (MvPolynomial.X false + MvPolynomial.X true)) := by
  have fixed : coeffMap (fun z : ℤ => z * z) (zero_mul 0)
      (MvPolynomial.X false + MvPolynomial.X true) = MvPolynomial.X false + MvPolynomial.X true := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_coeffMap, MvPolynomial.coeff_add, MvPolynomial.coeff_X', MvPolynomial.coeff_X']
    by_cases hm : Finsupp.single false 1 = m
    · have ht : Finsupp.single true 1 ≠ m := by
        rw [← hm, ne_eq, Finsupp.single_left_inj one_ne_zero]
        decide
      rw [if_pos hm, if_neg ht]
      decide
    · rw [if_neg hm]
      split <;> decide
  rw [fixed, map_add, poly_X, poly_X]
  intro e
  have c := congrArg (MvPolynomial.coeff (Finsupp.single () 1)) e
  rw [coeff_coeffMap, MvPolynomial.coeff_add, MvPolynomial.coeff_X] at c
  exact (by decide : (1 + 1 : ℤ) * (1 + 1) ≠ 1 + 1) c

end SHIGURE.Transitivity.Prism
