import Formal.SHIGURE.Part4.Ariadne.ParameterLawFixed

/-! # The constant part of the admissibility test in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

/-- Subtract the two core maps in the vector space of endomorphisms.
The result can be tested even when no frame exists for the input. -/
def coreTest (f : K.F) : A →ₗ[k] A :=
  (core M (K.left f)).toLinearMap - (core M (K.right f)).toLinearMap

/-- The constant test is exact on every face, with no nonemptiness
hypothesis about the ambient equations or the repair set. -/
theorem coreTest_iff :
    coreTest M K = 0 ↔ ∀ f, core M (K.left f) = core M (K.right f) := by
  constructor
  · intro h f
    have he : (core M (K.left f)).toLinearMap = (core M (K.right f)).toLinearMap :=
      sub_eq_zero.mp (congrFun h f)
    exact LinearEquiv.ext (LinearMap.congr_fun he)
  · intro h
    funext f
    change (core M (K.left f)).toLinearMap - (core M (K.right f)).toLinearMap = 0
    rw [h, sub_self]

/-- The test uses the *actual* linear parts at any supplied value. -/
theorem coreTest_actual :
    coreTest M K = 0 ↔
    ∀ f, (word (ref M d v) (K.left f)).linear = (word (ref M d v) (K.right f)).linear :=
  (coreTest_iff M K).trans (align_iff M d v K).symm

/-- Compute the entire vector of fixed-face constraints. -/
def fixedTest (U : Closed K) : P →ᵃ[k] (U.faces → A) :=
  AffineMap.pi (fun f : U.faces => defect M d K c f.val)

/-- Only the faces of the fixed part appear in this component. -/
theorem fixedTest_iff (U : Closed K) (h : ∀ f, core M (K.left f) = core M (K.right f)) :
    fixedTest M d K c U v = 0 ↔ U.Fixed (actual L M d v K c h) := by
  rw [fixed_iff]
  exact ⟨fun e f hf => congrFun e ⟨f, hf⟩,
    fun e => funext fun f => e f.val f.property⟩

end SHIGURE.Ariadne.AffineFamily
