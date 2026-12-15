import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialSimplex

/-! # Change of both rings in a standard polynomial resolution (C.1) -/

noncomputable section
namespace SHIGURE.PolynomialResolution
open MvPolynomial
universe u
variable {k l : Type u} [CommRing k] [CommRing l]
  (A : CommAlgCat.{u} k) (B : CommAlgCat.{u} l)
  (g : k →+* l) (f : A →+* B)

/-- Apply the base map to coefficients and the previous stage map to
labels. At stage zero this is the given map of the augmented terms. -/
def vary : ∀ n, stage A n →+* stage B n
  | 0 => f
  | n+1 => MvPolynomial.eval₂Hom (C.comp g) (fun x => X (vary n x))

/-- Degree zero of the augmented tower. -/
theorem vary_zero : vary A B g f 0 = f := rfl

/-- Each label is mapped by the previous stage. -/
theorem vary_name (n : ℕ) (x : stage A n) :
    vary A B g f (n+1) (name A n x) = name B n (vary A B g f n x) := by
  rw [vary]
  exact eval₂Hom_X' _ _ _

/-- Consecutive insertions of names commute with change of rings. -/
theorem vary_names {n m : ℕ} (h : n ≤ m) (x : stage A n) :
    vary A B g f m (names A h x) = names B h (vary A B g f n x) := by
  induction h with
  | refl => rw [names_refl, names_refl]
  | step h ih => rw [names_succ A h, names_succ B h, vary_name, ih]

/-- On positive stages the ring map acts by g on coefficients. -/
theorem vary_C (n : ℕ) (x : k) :
    vary A B g f (n+1) (algebraMap k (stage A (n+1)) x) =
      algebraMap l (stage B (n+1)) (g x) := by
  rw [vary]
  exact eval₂Hom_C _ _ x

/-- A commutative square on the original rings extends to every stage. -/
theorem vary_algebraMap (hf : ∀ x, f (algebraMap k A x) = algebraMap l B (g x))
    (n : ℕ) (x : k) :
    vary A B g f n (algebraMap k (stage A n) x) = algebraMap l (stage B n) (g x) := by
  cases n with
  | zero => exact hf x
  | succ n => exact vary_C A B g f n x

/-- To compare ring homomorphisms from a polynomial stage it suffices
to compare coefficients and names separately. -/
theorem stage_ring_ext {R : Type*} [CommRing R] {n : ℕ}
    {a b : stage A (n+1) →+* R}
    (hc : ∀ x, a (algebraMap k (stage A (n+1)) x) = b (algebraMap k (stage A (n+1)) x))
    (hx : ∀ x, a (name A n x) = b (name A n x)) : a = b :=
  MvPolynomial.ringHom_ext hc hx

end SHIGURE.PolynomialResolution
