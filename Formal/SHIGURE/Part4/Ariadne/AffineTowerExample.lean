import Formal.SHIGURE.Part4.Ariadne.AffineTowerData

/-! # A visible change in the fiber of Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

/-- Translation by one in the ground field and the identity have
the same projection and different actions at zero in every characteristic. -/
theorem test (k : Type u) [Field k] :
    (linear k k).map (arrow (translate k (1 : k))) = 𝟙 _ ∧
      (translate k (1 : k)) ≠ 1 := by
  refine ⟨map_arrow _, fun h => ?_⟩
  have u := congrArg (fun f : Vertical (linear k k) (point k k) =>
    (show k ≃ᵃ[k] k from arrow f) 0) h
  change (1 : k) + 0 = 0 at u
  exact one_ne_zero ((add_zero _).symm.trans u)

end SHIGURE.Ariadne.AffineTower
