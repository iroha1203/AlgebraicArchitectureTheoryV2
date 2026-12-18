import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPair

/-! # The universal property with three parameters (Setting 12.15) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
open TrivSqZeroExt
open scoped DualNumber
variable (k : Type u) [CommRing k]
variable {k} {B : Type v} [CommRing B] [Algebra k B]

/-- Extend the first two assignments by the third parameter. -/
def tripleLift (x : Fin 3 → B) (h : ∀ i, x i * x i = 0) : Triple k →ₐ[k] B :=
  step (pairLift (k := k) (fun i => x i.castSucc) (fun i => h i.castSucc)) (x 2) (h 2)

/-- The extension specializes all three parameters. -/
theorem tripleLift_apply (x : Fin 3 → B) (h : ∀ i, x i * x i = 0) (i : Fin 3) :
    tripleLift x h (three k i) = x i := by
  have eqn (j : Fin 2) :
      tripleLift x h (inl (two k j) : DualNumber (Pair k)) = x j.castSucc :=
    (step_inl _ _ _ _).trans (pairLift_apply _ _ j)
  have a := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  rcases a with rfl|rfl|rfl
  · exact eqn 0
  · exact eqn 1
  · exact step_eps _ _ _

/-- No other images need to be specified. -/
theorem triple_ext (f g : Triple k →ₐ[k] B) (h : ∀ i, f (three k i) = g (three k i)) :
    f = g := by
  change DualNumber (Pair k) →ₐ[k] B at f g
  refine step_ext ?_ (h 2)
  have e : f.comp (inlAlgHom k (Pair k) (Pair k)) =
      g.comp (inlAlgHom k (Pair k) (Pair k)) := by
    apply pair_ext
    exact Fin.forall_fin_two.mpr ⟨h 0,h 1⟩
  exact fun a => DFunLike.congr_fun e a

end SHIGURE.Mixed
