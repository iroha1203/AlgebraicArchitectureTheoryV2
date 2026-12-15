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

end SHIGURE.Transitivity.Prism
