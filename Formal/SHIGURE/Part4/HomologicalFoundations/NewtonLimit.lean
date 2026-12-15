import Formal.SHIGURE.Part4.HomologicalFoundations.NewtonIteration
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Convergence and simple root lifting (Appendix C.9, Lemma C.12)

Implementation notes. The natural map into the inverse limit gives precompleteness
for the coordinates and separation for the values. The difference matrix lets
us take the limit of polynomial evaluations without extra topology hypotheses.
-/

noncomputable section
namespace SHIGURE.SimpleRoot

open IsLocalRing MvPolynomial Matrix
universe u v
variable {R : Type u} [CommRing R] [IsLocalRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]
  (F : ι → MvPolynomial ι R) {a : ι → R}

/-- C.12, the Newton sequence is stationary modulo the m-th power from m on. -/
theorem newton_sub_mem (h : ∀ i, value F a i ∈ maximalIdeal R)
    (hu : IsUnit (jacobian F a).det) (i : ι) {m n : ℕ} (hm : m ≤ n) :
    newton F a n i - newton F a m i ∈ maximalIdeal R ^ m := by
  induction n, hm using Nat.le_induction with
  | base => rw [sub_self]; exact Ideal.zero_mem _
  | succ n hmn ih =>
    rw [← sub_add_sub_cancel _ (newton F a n i)]
    refine Ideal.add_mem _ ?_ ih
    exact Ideal.pow_le_pow_right (hmn.trans (Nat.lt_two_pow_self (n := n)).le)
      (newtonStep_sub_mem F (newton_estimate F h hu n).2 i)

/-- Each coordinate converges in the adic filtration of C.12. -/
theorem newton_converges [IsPrecomplete (maximalIdeal R) R]
    (h : ∀ i, value F a i ∈ maximalIdeal R) (hu : IsUnit (jacobian F a).det) :
    ∃ b : ι → R, ∀ n : ℕ, ∀ i, b i - newton F a n i ∈ maximalIdeal R ^ n := by
  have e (n : ℕ) : (maximalIdeal R ^ n • ⊤ : Submodule R R) = maximalIdeal R ^ n :=
    Ideal.mul_top _
  have hi (i : ι) := IsPrecomplete.prec' (I := maximalIdeal R) (fun n => newton F a n i)
    (by
      intro m n hmn
      rw [SModEq.sub_mem, e]
      simpa only [neg_sub] using (maximalIdeal R ^ m).neg_mem (newton_sub_mem F h hu i hmn))
  choose b hb using hi
  refine ⟨b, fun n i => ?_⟩
  have hm := (hb i n).symm
  rwa [SModEq.sub_mem, e] at hm

/-- C.12, separation makes the limit an actual root with the prescribed residue. -/
theorem newton_root [IsAdicComplete (maximalIdeal R) R]
    (h : ∀ i, value F a i ∈ maximalIdeal R) (hu : IsUnit (jacobian F a).det) :
    ∃ b, residue R ∘ b = residue R ∘ a ∧ value F b = 0 := by
  obtain ⟨b, hb⟩ := newton_converges F h hu
  refine ⟨b, Eq.trans ?_ (newton_estimate F h hu 1).1, ?_⟩
  · funext i
    apply sub_eq_zero.mp
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, residue_eq_zero_iff]
    simpa only [pow_one] using hb 1 i
  · funext i
    apply IsHausdorff.haus' (I := maximalIdeal R)
    intro n
    rw [SModEq.sub_mem, sub_zero, show (maximalIdeal R ^ n • ⊤ : Submodule R R) =
      maximalIdeal R ^ n from Ideal.mul_top _]
    obtain ⟨H, eq, _⟩ := difference_matrix F _ _ (hb n)
    rw [← sub_add_cancel (value F b) (value F (newton F a n)), eq, Pi.add_apply]
    apply Ideal.add_mem
    · rw [Matrix.mulVec, dotProduct]
      exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hb n j)
    · exact Ideal.pow_le_pow_right (Nat.lt_two_pow_self (n := n)).le
        ((newton_estimate F h hu n).2 i)

/-- Lemma C.12 for the canonical map into the inverse limit of the quotients. -/
theorem hensel_of_bijective (h : Function.Bijective (AdicCompletion.of (maximalIdeal R) R)) :
    Hensel R := by
  letI := AdicCompletion.of_bijective_iff.mp h
  exact (hensel_iff R).mpr fun _ G _ => newton_root G

/-- A simple residual root has exactly one lift in a Hensel local ring (C.12). -/
theorem Hensel.existsUnique (h : Hensel R) {n : ℕ}
    (G : Fin n → MvPolynomial (Fin n) R) (b : Fin n → ResidueField R)
    (hb : ∀ i, eval₂ (residue R) b (G i) = 0) (hd : (specialJacobian G b).det ≠ 0) :
    ∃! c, residue R ∘ c = b ∧ value G c = 0 := by
  obtain ⟨c, hc, hz⟩ := h n G b hb hd
  refine ⟨c, ⟨hc, hz⟩, fun d h' => unique G d c (h'.1.trans hc.symm) ?_ (h'.2.trans hz.symm)⟩
  rwa [← simple_iff_unit, hc]

end SHIGURE.SimpleRoot
