import Formal.SHIGURE.Part4.DeformationsObstructions.SiteNerveTest
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteCochains
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteLow
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteComplex
import Formal.SHIGURE.Part4.DeformationsObstructions.SiteDifference
import Mathlib.Algebra.Category.Grp.Yoneda

/-! # The self-intersection term in the differential of Section 12.7

## Implementation notes

Integer-valued functions distinguish the two points of the single cover
member. The constant presheaf with value ℤ would give identical restriction
maps along both projections. Evaluating on the chosen slice products keeps
the two maps of (12.7) visible without choosing coordinates on a product.
-/

noncomputable section
namespace SHIGURE.SiteCech.Test
open CategoryTheory

/-- Coefficients for the self-intersection test of (12.7), with pullback
given by precomposition along the actual map of sets. -/
abbrev integerFunctions : (Type 0)ᵒᵖ ⥤ Ab.{0} :=
  AddCommGrpCat.coyonedaType.flip.obj (AddCommGrpCat.of ℤ)

/-- Read a function on the cover member on the one-term products of §12.7. -/
def sheet (f : Bool → ℤ) : Cochains pairs integerFunctions 0 :=
  encode pairs integerFunctions (fun _ => f)

/-- For this split cover the degree-zero condition in §12.7 detects
exactly the functions constant on the fiber. -/
theorem sheet_closed_iff (f : Bool → ℤ) :
    delta pairs integerFunctions 0 (sheet f) = 0 ↔ ∀ b c, f b = f c := by
  constructor
  · intro h b c
    obtain ⟨x, hc, hb⟩ := independent c b
    let s := fun _ : Fin 2 => ()
    have e := congrFun h s
    rw [sheet, difference] at e
    have v := congrFun e (x.left ())
    change f ((x ≫ pairs.proj s 1).left ()) - f ((x ≫ pairs.proj s 0).left ()) = 0 at v
    rw [hb, hc] at v
    exact sub_eq_zero.mp v
  · intro h
    funext s
    rw [sheet, difference]
    funext x
    exact sub_eq_zero.mpr (h ((pairs.proj s 1).left x) ((pairs.proj s 0).left x))

/-- The two local values in the negative test for degree-zero descent. -/
def mark (b : Bool) : ℤ := if b then 1 else 0

/-- Omitting the repeated pair in §12.7 would miss this nonzero differential. -/
theorem mark_not_closed : delta pairs integerFunctions 0 (sheet mark) ≠ 0 := by
  intro h
  exact one_ne_zero (α := ℤ) ((sheet_closed_iff mark).mp h true false)

/-- The nonzero difference is closed by the triple identity and has
zero class in the actual first cohomology group of §12.7. -/
theorem mark_class_zero :
    classOf pairs integerFunctions 1
      ⟨delta pairs integerFunctions 0 (sheet mark), square pairs integerFunctions (sheet mark)⟩ =
      0 :=
  (classOf_zero pairs integerFunctions (n := 0) _).mpr ⟨sheet mark, rfl⟩

end SHIGURE.SiteCech.Test
