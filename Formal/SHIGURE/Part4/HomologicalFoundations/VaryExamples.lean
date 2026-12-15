import Formal.SHIGURE.Part4.HomologicalFoundations.VaryAction
import Mathlib.Data.ZMod.Basic

/-! # Identifications of labels under a change of base (C.1) -/

namespace SHIGURE.PolynomialResolution
universe u
variable {k l : Type u} [CommRing k] [CommRing l]
  (A : CommAlgCat.{u} k) (B : CommAlgCat.{u} l) (g : k →+* l) (f : A →+* B)

/-- Distinct labels that become equal after applying a ring map still give
distinct elements before the map, even after arbitrarily many free steps. -/
theorem vary_collision [Nontrivial k] (x y : A) (hne : x ≠ y) (he : f x = f y) (n : ℕ) :
    ∃ a b : stage A n, a ≠ b ∧ vary A B g f n a = vary A B g f n b := by
  induction n with
  | zero => exact ⟨x, y, hne, he⟩
  | succ n ih =>
    obtain ⟨a, b, hab, hm⟩ := ih
    refine ⟨name A n a, name A n b, fun h => hab (MvPolynomial.X_injective h), ?_⟩
    rw [vary_name, vary_name, hm]

/-- Reduction modulo two collapses labels at every stage of the
resolution despite being compatible with the augmentation. -/
theorem mod_two_collision (n : ℕ) :
    let A := CommAlgCat.of ℤ ℤ
    let B := CommAlgCat.of (ZMod 2) (ZMod 2)
    let g := Int.castRingHom (ZMod 2)
    (∃ a b : stage A n, a ≠ b ∧ vary A B g g n a = vary A B g g n b) ∧
      ∀ x : stage A n, g (pull A (empty n) x) = pull B (empty n) (vary A B g g n x) := by
  let A := CommAlgCat.of ℤ ℤ
  let B := CommAlgCat.of (ZMod 2) (ZMod 2)
  let g := Int.castRingHom (ZMod 2)
  refine ⟨vary_collision A B g g (0 : ℤ) 2 (by decide) ?_ n,
    vary_augment A B g g (fun _ => rfl) n⟩
  change (0 : ZMod 2) = ((2 : ℤ) : ZMod 2)
  decide

end SHIGURE.PolynomialResolution
