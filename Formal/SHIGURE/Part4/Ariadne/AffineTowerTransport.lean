import Formal.SHIGURE.Part4.Ariadne.AffineTowerSpace
import Formal.SHIGURE.Part4.Ariadne.AffineTowerCentral

/-! # Computing (11.1) on the original space in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))

/-- Theorem 11.13. The unique transport on the actual projection
kernel acts through the reference linear part on each edge. -/
theorem edge (a : Edge V) (b : (selection L R).A a.1) :
    label L R a.2.1 ((selection L R).edgeRho a b) =
      (R a).linear (label L R a.1 b) := by
  obtain ⟨x, y, a⟩ := a
  apply (label L R y).eq_symm_apply.mp
  symm
  apply (selection L R).rho_unique a.toPath b
  rw [Selection.path_edge, base, action_symm, action]
  exact (move _ _).symm

/-- Bijectivity of the kernel transport is derived from the given
invertibility of the affine map. -/
theorem bijective (a : Edge V) : Function.Bijective ((selection L R).edgeRho a) := by
  have h : ⇑((selection L R).edgeRho a) =
      (label L R a.2.1).symm ∘ (R a).linear ∘ (label L R a.1) := by
    funext b
    exact (label L R a.2.1).eq_symm_apply.mpr (edge L R a b)
  rw [h]
  exact (label L R a.2.1).symm.bijective.comp
    ((R a).linear.bijective.comp (label L R a.1).bijective)

/-- The linearity hypothesis of Theorem 11.7 for this tower. -/
theorem scalar (a : Edge V) (r : k) (b : (selection L R).A a.1) :
    (selection L R).edgeRho a (r • b) = r • (selection L R).edgeRho a b := by
  apply (line L R a.2.1).injective
  rw [map_smul (line L R a.2.1)]
  change label L R a.2.1 ((selection L R).edgeRho a (r • b)) =
    r • label L R a.2.1 ((selection L R).edgeRho a b)
  rw [edge, edge, ← map_smul (R a).linear]
  exact congrArg (R a).linear (map_smul (line L R a.1) r b)

end SHIGURE.Ariadne.AffineTower
