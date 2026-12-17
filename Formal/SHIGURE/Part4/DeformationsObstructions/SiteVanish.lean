import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCorrect
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteGlue

/-! # The lifting criterion of Theorem 12.13 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}}
variable {ι : M ⟶ E} {π : E ⟶ Q} {s : Q.obj (op W)}
namespace Kernel
variable (k : Kernel ι π)

/-- The specified class vanishes precisely when the section lifts globally.
Only the middle sheaf needs gluing. Separation in the target identifies
the resulting image with the original section. -/
theorem vanishing {J : GrothendieckTopology C}
    (hU : Sieve.ofArrows (fun i => (U i).left) (arrows U) ∈ J W)
    (hE : Presheaf.IsSheaf J (E ⋙ forget Ab))
    (hQ : Presheaf.IsSheaf J (Q ⋙ forget Ab))
    (h : Nonempty (Choices U π s)) :
    k.specified N h = 0 ↔ ∃ z, π.app (op W) z = s := by
  constructor
  · intro e
    obtain ⟨x⟩ := h
    rw [k.specified_eq N _ x,classOf_zero N M (n := 0)] at e
    obtain ⟨a,ha⟩ := e
    obtain ⟨y,hy⟩ := k.correct N x a ha
    obtain ⟨z,hz,_⟩ := glue N E hU hE y.val hy
    refine ⟨z,separated Q hU hQ ?_⟩
    rw [← push_localize,hz,y.property]
  · rintro ⟨z,hz⟩
    exact k.necessary N h z hz

end Kernel

end SHIGURE.SiteCech
