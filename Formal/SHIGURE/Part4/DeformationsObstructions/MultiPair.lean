import Formal.SHIGURE.Part4.DeformationsObstructions.MultiLift

/-! # The universal property with two parameters (Setting 12.15) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]
variable {k} {B : Type v} [CommRing B] [Algebra k B]

/-- Adjoin the first two parameters in order. -/
def pairLift (x : Fin 2 → B) (h : ∀ i, x i * x i = 0) : Pair k →ₐ[k] B :=
  step (step (Algebra.ofId k B) (x 0) (h 0)) (x 1) (h 1)

/-- Both generators have the requested values. -/
theorem pairLift_apply (x : Fin 2 → B) (h : ∀ i, x i * x i = 0) (i : Fin 2) :
    pairLift x h (two k i) = x i := by
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_,?_⟩
  · exact (step_inl _ _ _ ε).trans (step_eps _ _ _)
  · exact step_eps _ _ _

/-- The two generators determine a morphism out of the parameter ring. -/
theorem pair_ext (f g : Pair k →ₐ[k] B) (h : ∀ i, f (two k i) = g (two k i)) :
    f = g := by
  change DualNumber (DualNumber k) →ₐ[k] B at f g
  refine step_ext ?_ (h 1)
  have e : f.comp (inlAlgHom k (DualNumber k) (DualNumber k)) =
      g.comp (inlAlgHom k (DualNumber k) (DualNumber k)) :=
    step_ext (fun a => (f.commutes a).trans (g.commutes a).symm) (h 0)
  exact fun a => DFunLike.congr_fun e a

end SHIGURE.Mixed
