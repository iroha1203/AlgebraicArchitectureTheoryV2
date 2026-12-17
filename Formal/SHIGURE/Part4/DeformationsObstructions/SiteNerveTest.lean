import Formal.SHIGURE.Part4.DeformationsObstructions.SiteReindex
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-! # Repeated positions in the fiber of a two-element set -/

noncomputable section
namespace SHIGURE.SiteCech
open CategoryTheory CategoryTheory.Limits
universe u v w t
namespace Test


/-- A single split map onto the one-element base. -/
def two : Unit → Over (Unit : Type) :=
  fun _ => Over.mk (show Bool ⟶ Unit from ↾fun _ => ())

/-- Use actual finite products in the slice of sets. -/
def pairs : Nerve two := nerve two (by intro n s; infer_instance)

/-- Two choices above the unique base point. -/
def pick (b : Bool) : Over.mk (𝟙 (Unit : Type)) ⟶ two () :=
  Over.homMk (show Unit ⟶ Bool from ↾fun _ => b) (by ext x; rfl)

/-- In the products of Section 12.7 the two positions are independent even
for a singleton cover. -/
theorem independent (b c : Bool) :
    ∃ x : Over.mk (𝟙 (Unit : Type)) ⟶ pairs.obj (fun _ : Fin 2 => ()),
    x ≫ pairs.proj (fun _ : Fin 2 => ()) 0 = pick b ∧
    x ≫ pairs.proj (fun _ : Fin 2 => ()) 1 = pick c := by
  let p (i : Fin 2) := pick (if i = 0 then b else c)
  let h := pairs.limit (fun _ : Fin 2 => ())
  exact ⟨Fan.IsLimit.lift h p,Fan.IsLimit.fac h p 0,Fan.IsLimit.fac h p 1⟩

/-- Replacing a self-intersection by the original member would identify
these two different projections. -/
theorem distinct : pairs.proj (fun _ : Fin 2 => ()) 0 ≠ pairs.proj (fun _ : Fin 2 => ()) 1 := by
  intro e
  obtain ⟨x,a,b⟩ := independent true false
  rw [e,b] at a
  exact Bool.false_ne_true (congrArg (fun z => z.left ()) a)

end Test

end SHIGURE.SiteCech
