import Formal.SHIGURE.Part4.Ariadne.PathSeamRestrict

/-! # The ordinary homotopy pullback in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory Limits

/-- Form the ordinary homotopy pullback using the two actual restrictions. -/
abbrev Ordinary := CategoricalPullback (leg false) (leg true)

/-- Read the vector from the specified overlap isomorphism. -/
def seam (a : Ordinary) : F := seamHom _ _ a.iso.hom

/-- Both sides are unique and any comparison on their overlap is valid. -/
def crossing (t : F) : Ordinary :=
  let a := (frozenUnique (part false)).default
  let b := (frozenUnique (part true)).default
  ⟨a,b,asIso (freeArrow ((leg false).obj a) ((leg true).obj b) t)⟩

/-- The three choices of overlap isomorphism are distinguished by their vectors. -/
theorem seam_crossing (t : F) : seam (crossing t) = t :=
  vector_translate (k := F) t

/-- The two local objects carry no further choice. -/
theorem seam_injective : Function.Injective seam := by
  rintro ⟨a,b,f⟩ ⟨a',b',g⟩ h
  obtain rfl := frozen_eq a a'
  obtain rfl := frozen_eq b b'
  have he : f = g := Iso.ext ((seamHom _ _).injective h)
  cases he
  rfl

/-- The object set of the actual pullback is the whole field. -/
def seamEquiv : Ordinary ≃ F where
  toFun := seam
  invFun := crossing
  left_inv a := seam_injective (seam_crossing (seam a))
  right_inv := seam_crossing

end SHIGURE.Ariadne.TwoStep
