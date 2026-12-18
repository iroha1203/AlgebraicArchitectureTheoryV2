import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBinary

/-! # Dual-number coordinates of the tangent space in Theorem 12.16(4)

## Implementation notes

Use the k-algebra map to the dual numbers rather than comparing
coordinate tuples of different lengths. Projecting to the first axis
of the pair algebra computes this map on all polynomials without a
new expansion or any division by factorials.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)
variable [Fintype ι]
open scoped DualNumber

/-- Forget the second parameter and its product with the first. -/
def firstAxis : Pair k →ₐ[k] DualNumber k where
  toFun x := x.1
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- The infinitesimal assignment on the chosen generators. -/
def dualAt (a b : ι → k) (i : ι) : DualNumber k := (a i,b i)

omit [Fintype ι] in
/-- Evaluation on the first axis gives the ordinary linear coefficient. -/
theorem dual_eval (a b : ι → k) (p : MvPolynomial ι k) :
    aeval (dualAt a b) p = (aeval a p,(terms a p).d b) := by
  have h : aeval (dualAt a b) = firstAxis.comp (aeval (pairAt a b 0 0)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  rw [h,AlgHom.comp_apply,read_pair]
  rfl

/-- Exactly the tangent vectors occur as dual-number points. -/
theorem dual_iff (b : ι → k) :
    (∃ f : A →ₐ[k] DualNumber k, ∀ i, f (S.val i) = dualAt (center S) b i) ↔
    b ∈ Tangent S := by
  rw [point_iff,tangent_iff]
  apply forall_congr'
  intro x
  rw [dual_eval,center_zero]
  change ((0 : k),_) = ((0 : k),(0 : k)) ↔ _
  rw [Prod.mk.injEq,eq_self,true_and]

end SHIGURE.Mixed
