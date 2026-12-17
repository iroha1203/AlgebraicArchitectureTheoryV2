import Formal.SHIGURE.Part4.DeformationsObstructions.SiteMap
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCompatible

/-! # Sectionwise kernels in Theorem 12.13

## Implementation notes

The kernel is taken on every object. Requiring surjectivity on
sections would give global lifts in advance and remove the obstruction.
The only lifts used here will be on the individual cover members.
-/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) {M E Q : Cᵒᵖ ⥤ Ab.{t}}
variable (ι : M ⟶ E) (π : E ⟶ Q)

/-- The left exact part of (12.6) on sections. -/
structure Kernel : Prop where
  /-- The coefficient inclusion is injective on every domain. -/
  mono : ∀ X : C, Function.Injective (ι.app (op X))
  /-- The coefficient sections give exactly the zero fiber. -/
  exact : ∀ (X : C) (x : E.obj (op X)),
    π.app (op X) x = 0 ↔ ∃ y, ι.app (op X) y = x

namespace Kernel
variable {ι π} (k : Kernel ι π)
include k

/-- Coefficient cochains are detected in the middle group. -/
theorem injective (n : ℕ) : Function.Injective (act N ι n) := by
  intro x y e
  exact funext fun s => k.mono _ (congrFun e s)

/-- Recover a unique coefficient cochain whenever the composite is zero. -/
theorem recover (x : Cochains N E n) (h : act N π n x = 0) :
    ∃! y, act N ι n y = x := by
  choose y hy using fun s => (k.exact _ (x s)).mp (congrFun h s)
  exact ⟨y,funext hy,fun z hz => k.injective N n (hz.trans (funext hy).symm)⟩

/-- Recover a unique section on every original member of the cover. -/
theorem entries (x : Entries (U := U) E) (h : push π x = 0) :
    ∃! y, push ι y = x := by
  choose y hy using fun i => (k.exact _ (x i)).mp (congrFun h i)
  exact ⟨y,funext hy,fun z hz => funext fun i => k.mono _ ((congrFun hz i).trans (hy i).symm)⟩

end Kernel

end SHIGURE.SiteCech
