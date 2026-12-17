import Formal.SHIGURE.Part4.Ariadne.ObserveFailureSheaf

/-! # Reading constant sections on connected intervals -/

noncomputable section
namespace SHIGURE.Ariadne.Observation.Line
open CategoryTheory TopCat TopologicalSpace Opposite
universe u
variable (k : Type u)

/-- Restrict a locally constant function to a half-line. -/
def onInterval {I : Set ℝ} (h : ∀ x ∈ I, x ≠ (0 : ℝ))
    (f : LocallyConstant punctured k) : LocallyConstant I k :=
  f.comap ⟨fun x => ⟨x.val,h _ x.property⟩, continuous_subtype_val.subtype_mk _⟩

/-- On a connected interval missing zero every section takes a single value. -/
theorem on_interval {I : Set ℝ} (h : ∀ x ∈ I, x ≠ (0 : ℝ)) (hc : _root_.IsPreconnected I)
    (f : LocallyConstant punctured k) (x y : punctured)
    (hx : x.val ∈ I) (hy : y.val ∈ I) : f x = f y := by
  letI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hc
  exact (onInterval k h f).apply_eq_of_preconnectedSpace ⟨_,hx⟩ ⟨_,hy⟩

/-- Sections over the connected real line are constant. -/
def whole : Sections k ⊤ ≃ k where
  toFun f := sections k ⊤ f ⟨(0 : ℝ),trivial⟩
  invFun a := (sections k ⊤).symm (LocallyConstant.const _ a)
  left_inv f := by
    apply (sections k ⊤).injective
    rw [Equiv.apply_symm_apply]
    ext x
    let g : LocallyConstant ℝ k :=
      (sections k ⊤ f).comap ⟨fun t => ⟨t,trivial⟩, continuous_id.subtype_mk _⟩
    exact g.apply_eq_of_preconnectedSpace 0 x.val
  right_inv a := by simp

end SHIGURE.Ariadne.Observation.Line
