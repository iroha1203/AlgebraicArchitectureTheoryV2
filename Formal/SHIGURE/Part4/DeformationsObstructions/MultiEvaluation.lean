import Formal.SHIGURE.Part4.DeformationsObstructions.MultiSpace

/-! # Evaluation of the Law at the chosen point of Setting 12.15 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open Algebra Extension MvPolynomial
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι)

/-- Evaluating through the chosen generators is evaluation at the coordinates. -/
theorem center_eval (p : MvPolynomial ι k) :
    algebraMap A k (aeval S.val p) = aeval (center S) p := by
  let a := IsScalarTower.toAlgHom k A k
  have h : a.comp (aeval S.val) = aeval (center S) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  exact DFunLike.congr_fun h p

/-- The chosen point kills every polynomial in the relation ideal. -/
theorem center_zero (x : S.toExtension.ker) : aeval (center S) x.val = 0 := by
  rw [← center_eval]
  have h : aeval S.val x.val = 0 := S.aeval_val_eq_zero x.property
  rw [h,map_zero]

/-- Evaluate a conormal functional on an actual relation. -/
def read (f : Functional S) (x : S.toExtension.ker) : k :=
  f (Extension.Cotangent.mk x)

omit [IsScalarTower k A k] in
/-- Testing on all relations detects equality in E. -/
theorem read_ext {f g : Functional S} (h : ∀ x, read S f x = read S g x) : f = g := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := Conormal.relation_surjective S y
  exact h x

end SHIGURE.Mixed
