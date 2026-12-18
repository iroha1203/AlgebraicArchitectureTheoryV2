import Formal.SHIGURE.Part4.DeformationsObstructions.MultiStep
import Mathlib.Tactic.Ring

/-! # Corrected mixed terms under multiplication by a variable in Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open MvPolynomial
variable {k : Type u} [CommRing k] {ι : Type v}
variable (a : ι → k) (p : MvPolynomial ι k)
namespace Terms
variable {a p} {F G : Terms ι k}

/-- The four second-order contributions in the product are the same
for each pair. -/
theorem next_pair (a : ι → k) (p : MvPolynomial ι k) (F : Terms ι k)
    (i : ι) (u v x : ι → k) :
    (aeval a p * x i + F.d u * v i) + (F.d v * u i + F.pair u v x * a i) =
      (F.nextTerm a p i).pair u v x := by
  simp only [pair_eq,nextTerm_d,nextTerm_b]
  ring

/-- All corrected inputs may vary independently in the induction step.
Only one factor of degree two can contribute to the top term. -/
theorem Expands.nextTerm (h : F.Expands a p) (i : ι) :
    (F.nextTerm a p i).Expands a (p * X i) := by
  constructor
  · intro u v x
    rw [map_mul,h.two,aeval_X,pairAt_apply,pack₂_mul,map_mul,aeval_X,pack₂_eq]
    exact ⟨rfl,rfl,rfl,next_pair a p F i u v x⟩
  · intro u v w x y z t
    rw [map_mul,h.three,aeval_X,tripleAt_apply,pack₃_mul,map_mul,aeval_X,pack₃_eq]
    refine ⟨rfl,rfl,rfl,rfl,next_pair a p F i u v x,next_pair a p F i u w y,
      next_pair a p F i v w z,?_⟩
    simp only [pair_eq,residual_eq,nextTerm_d,nextTerm_b,nextTerm_c]
    ring

end Terms

end SHIGURE.Mixed
