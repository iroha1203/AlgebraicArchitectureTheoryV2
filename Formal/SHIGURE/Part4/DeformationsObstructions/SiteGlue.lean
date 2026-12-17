import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCompatible

/-! # Gluing over the chosen sieve of Section 12.7 -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
variable {C : Type u} [Category.{v} C] {W : C} {I : Type w} (U : I → Over W)
  {n m l : ℕ}
open Opposite Nerve
variable {U} (N : Nerve U) (M : Cᵒᵖ ⥤ Ab.{t})
variable {J : GrothendieckTopology C}
  (hU : Sieve.ofArrows (fun i => (U i).left) (arrows U) ∈ J W)
  (hM : Presheaf.IsSheaf J (M ⋙ forget Ab))
include hU hM

/-- Closed zero cochains glue uniquely on W, by the sheaf condition. -/
theorem glue (x : Entries (U := U) M) (h : delta N M 0 (encode N M x) = 0) :
    ∃! y, localize (U := U) M y = x := by
  have hm := (isSheaf_iff_isSheaf_of_type _ _).mp hM
  obtain ⟨y,a,b⟩ := (Presieve.isSheafFor_arrows_iff (M ⋙ forget Ab) (arrows U)).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hm _ hU)) x ((matching N M x).mp h)
  exact ⟨y,funext a,fun z hz => b z (congrFun hz)⟩

/-- Two sections are equal once their restrictions agree. -/
theorem separated : Function.Injective (localize (U := U) M) := by
  intro x y e
  have hm := (isSheaf_iff_isSheaf_of_type _ _).mp hM
  apply (Presieve.isSheafFor_ofArrows_iff_bijective_toCompabible
    (M ⋙ forget Ab) (arrows U)).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (hm _ hU)) |>.1
  exact Subtype.ext e

end SHIGURE.SiteCech
