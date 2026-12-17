import Formal.SHIGURE.Part4.Ariadne.ParameterLawCore
import Formal.SHIGURE.Part4.Ariadne.ParameterLawScript

/-! # The complete affine equations in Theorem 11.11 -/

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

/-- One affine map on the ambient space packages the core, three-cell
and fixed-part tests. A nonzero constant core equation is allowed. -/
def equations :
    P →ᵃ[k] ((K.F → A →ₗ[k] A) × (K.G → A) × (U.faces → A)) :=
  (AffineMap.const k P (coreTest M K)).prod
    ((AffineMap.pi (balance M K c)).prod (fixedTest M d K c U))

/-- The admissible parameters are defined without an initial realization. -/
def locus : Set P := {w | equations M d K c U w = 0}

/-- Theorem 11.11. The zero locus is exactly the set of parameters
giving actual operations with all three kinds of consistency. -/
theorem mem_locus :
    v ∈ locus M d K c U ↔
    ∃ h : ∀ f, core M (K.left f) = core M (K.right f),
      (actual L M d v K c h).Coherent ∧ U.Fixed (actual L M d v K c h) := by
  change (coreTest M K, (fun g => balance M K c g v), fixedTest M d K c U v) =
    ((0 : K.F → A →ₗ[k] A), 0, 0) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq, coreTest_iff]
  constructor
  · rintro ⟨h, hg, hu⟩
    exact ⟨h, (coherent_iff L M d v K c h).mpr (fun g => congrFun hg g),
      (fixedTest_iff L M d v K c U h).mp hu⟩
  · rintro ⟨h, hg, hu⟩
    exact ⟨h, funext ((coherent_iff L M d v K c h).mp hg),
      (fixedTest_iff L M d v K c U h).mpr hu⟩

end SHIGURE.Ariadne.AffineFamily
