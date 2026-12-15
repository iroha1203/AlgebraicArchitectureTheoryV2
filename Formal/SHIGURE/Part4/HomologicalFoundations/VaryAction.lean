import Formal.SHIGURE.Part4.HomologicalFoundations.VaryStage

/-!
# Naturality of the augmented polynomial resolution (Appendix C.1)

For a commutative square of rings, compare the two composite ring maps
on coefficients and on names. This covers faces, degeneracies and the
augmentation even when the two base rings differ.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
universe u
variable {k l : Type u} [CommRing k] [CommRing l]
  (A : CommAlgCat.{u} k) (B : CommAlgCat.{u} l)
  (g : k →+* l) (f : A →+* B)
  {n m : ℕ}

/-- API for `act` in C.1. The original square gives compatibility on
coefficients even when all layers collapse to the augmented term. -/
theorem vary_act (hf : ∀ x, f (algebraMap k A x) = algebraMap l B (g x))
    {c : ℕ →o ℕ} (z : c 0 = 0) (e : c n = m) (x : stage A n) :
    vary A B g f m (act A c z n m e x) = act B c z n m e (vary A B g f n x) := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := e.symm.trans z
    rw [act_zero, act_zero]
  | succ n ih =>
    have h : (vary A B g f m).comp (act A c z (n+1) m e).toRingHom =
        (act B c z (n+1) m e).toRingHom.comp (vary A B g f (n+1)) := by
      apply stage_ring_ext A (n := n)
      · intro r
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes, vary_algebraMap A B g f hf]
      · intro y
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [act_name, vary_names, vary_name, act_name, ih rfl]
    exact DFunLike.congr_fun h x

/-- For the resolution in C.1, a square of ring maps induces stage maps
compatible with every simplicial operator via its inverse image of layers. -/
theorem vary_pull (hf : ∀ x, f (algebraMap k A x) = algebraMap l B (g x))
    (u : Fin m →o Fin n) (x : stage A n) :
    vary A B g f m (pull A u x) = pull B u (vary A B g f n x) :=
  vary_act A B g f hf (cut_zero u) (cut_top u) x

/-- API for the augmentation in C.1. The empty ordinal recovers the
given map `f` on the augmented terms of the square. -/
theorem vary_augment (hf : ∀ x, f (algebraMap k A x) = algebraMap l B (g x))
    (n : ℕ) (x : stage A n) :
    f (pull A (empty n) x) = pull B (empty n) (vary A B g f n x) :=
  vary_pull A B g f hf (empty n) x

end SHIGURE.PolynomialResolution
