import Formal.SHIGURE.Part4.HomologicalFoundations.PrismBasic

/-! # Transport along face-preserving maps (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Prism
open PolynomialResolution CategoryTheory
universe u

variable {X Z : ℕ → Type u} {d : ∀ n : ℕ, ℕ → X (n+1) → X n}
  {e : ∀ n : ℕ, ℕ → Z (n+1) → Z n} {F G : ∀ n, Z n → Z n}

/-- Apply degreewise maps before and after a prism. Only commutation
with faces is required. In C.1 the intermediate labels are fixed. -/
def through (p : Step e F G) (v : ∀ n, X n → Z n) (w : ∀ n, Z n → X n)
    (hv : ∀ n i, i ≤ n+1 → ∀ x, v n (d n i x) = e n i (v (n+1) x))
    (hw : ∀ n i, i ≤ n+1 → ∀ z, d n i (w (n+1) z) = w n (e n i z)) :
    Step d (fun n => w n ∘ F n ∘ v n) (fun n => w n ∘ G n ∘ v n) where
  h n i x := w (n+1) (p.h n i (v n x))
  start n x := by rw [hw n 0 (by omega), p.start]; rfl
  finish n x := by rw [hw n _ le_rfl, p.finish]; rfl
  inner n i hi x := by
    rw [hw n _ (by omega), hw n _ (by omega), p.inner n i hi]
  low n i j hji hi x := by
    rw [hw _ _ (by omega), p.low n i j hji hi, hv _ _ (by omega)]
  high n i j hij hj x := by
    rw [hw _ _ (by omega), p.high n i j hij hj, hv _ _ (by omega)]

end SHIGURE.Transitivity.Prism
