import Formal.SHIGURE.Part4.Ariadne.ParameterLawEquations
import Formal.SHIGURE.Part4.Ariadne.ParameterLawCoefficient

/-! # Realizing every allowed parameter in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

variable (U : Closed K)

/-- Read the necessary core condition from a single admissible value. -/
theorem aligned (p : locus M d K c U) :
    ∀ f, core M (K.left f) = core M (K.right f) :=
  ((mem_locus (fun _ => 1) M d p.val K c U).mp p.property).choose

/-- All allowed parameters produce actual frames, with any choice of
original operations. No inhabitant is needed to define this family. -/
def realize (p : locus M d K c U) : Frame K (selection L (ref M d p.val)) :=
  actual L M d p.val K c (aligned M d K c U p)

/-- The family obeys both the specified three-cell comparisons
and every fixed reference law, including on a proper closed part. -/
theorem realize_laws (p : locus M d K c U) :
    (realize L M d K c U p).Coherent ∧ U.Fixed (realize L M d K c U p) := by
  obtain ⟨_, h⟩ := (mem_locus L M d p.val K c U).mp p.property
  exact h

/-- On a prescribed affine subspace the constant and all parameter
columns suffice to verify the complete list of equations. -/
theorem locus_test {Q : Type*} [AddCommGroup Q] [Module k Q]
    {ι : Type*} (u : Q →ᵃ[k] P) (b : Module.Basis ι k Q) :
    (∀ q, u q ∈ locus M d K c U) ↔ equations M d K c U (u 0) = 0 ∧
      ∀ j, (equations M d K c U).linear (u.linear (b j)) = 0 :=
  vanishes_iff_coefficients (equations M d K c U) u b

end SHIGURE.Ariadne.AffineFamily
