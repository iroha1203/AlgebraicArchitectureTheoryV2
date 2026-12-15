import Formal.SHIGURE.Part4.DeformationsObstructions.SupportLaw
import Formal.SHIGURE.Part2.Quantities.NilpotentExample

/-! # One change at a time misses an actual violation (Theorem 12.11) -/

noncomputable section
namespace SHIGURE.PartialChange
open MvPolynomial
universe u v
variable {k : Type u} [CommRing k] {σ : Type v}

/-- With two parameters the product belongs to (12.5) for r = 1
and vanishes on each single change, while the first variable survives. -/
theorem two_changes (k : Type u) [CommRing k] [Nontrivial k] :
    let x := X (0 : Fin 2) (R := k)
    let y := X (1 : Fin 2) (R := k)
    x*y ∈ squarefreeIdeal k (Fin 2) 1 ∧
      retain k {0} (x*y) = 0 ∧ retain k {1} (x*y) = 0 ∧ retain k {0} x ≠ 0 := by
  intro x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Finset.prod_pair (show (0 : Fin 2) ≠ 1 by decide), x, y] using
      (prod_mem (k := k) (r := 1) ({0,1} : Finset (Fin 2)) (by decide))
  · rw [map_mul, show retain k {0} y = 0 from retain_of_notMem _ (by decide), mul_zero]
  · rw [map_mul, show retain k {1} x = 0 from retain_of_notMem _ (by decide), zero_mul]
  · rw [show retain k {0} x = x from retain_of_mem _ (by decide)]
    exact X_ne_zero _

open Quantities
variable (k : Type u) [CommRing k] [Nontrivial k] {sig : Signature.{u}} (A : Structure sig)

/-- Give the square-zero Law of Example 5.7 the quantity x*y. The
Law holds identically on all single changes and fails on the full chart. -/
theorem mixed_violation :
    let P := nilpotentPresentation k A
    let q : P.Candidate (MvPolynomial (Fin 2) k) := fun _ _ => X 0 * X 1
    (∀ S : Finset (Fin 2), S.card ≤ 1 → P.Holds (restrictCandidate P q S)) ∧
      ¬ P.Holds (restrictCandidate P q Finset.univ) := by
  intro P q
  have h := (two_changes k).1
  constructor
  · intro S hs l e
    let p : MvPolynomial (Fin 2) k := retain k S (X 0 * X 1)
    change p * p = algebraMap k _ 0
    rw [show p = 0 from retain_of_mem_squarefree h S hs, zero_mul, map_zero]
  · intro hv
    have hh := hv PUnit.unit PUnit.unit
    let p : MvPolynomial (Fin 2) k := retain k Finset.univ (X 0 * X 1)
    change p * p = algebraMap k _ 0 at hh
    have e : eval (fun _ => (1 : k)) p = 1 := by
      unfold p
      rw [map_mul, retain_of_mem _ (Finset.mem_univ _), retain_of_mem _ (Finset.mem_univ _),
        map_mul, eval_X, eval_X, mul_one]
    rw [map_zero] at hh
    have hc := congrArg (eval (fun _ => (1 : k))) hh
    rw [map_mul, e, one_mul, map_zero] at hc
    exact one_ne_zero hc

end SHIGURE.PartialChange
