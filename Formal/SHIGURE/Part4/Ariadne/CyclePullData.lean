import Formal.SHIGURE.Part4.Ariadne.CycleLocalRestrict

/-! # The empty-scope pullback in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory Limits
variable (T : A ≃ₗ[F] A)

/-- Use both restriction functors on the actual scoped local repairs. -/
abbrev Ordinary := CategoricalPullback (leg T ∅ false) (leg T ∅ true)

/-- The two translations of the specified comparison. -/
def seam (a : Ordinary T) : A × A := seamHom T _ _ a.iso.hom

/-- Every pair of translations occurs. -/
def crossing (z : A × A) : Ordinary T :=
  let a := origin T ∅ false
  let b := origin T ∅ true
  ⟨a,b,asIso (freeArrow T ((leg T ∅ false).obj a) ((leg T ∅ true).obj b) z)⟩

/-- Reading the constructed crossing recovers the entire pair. -/
theorem seam_crossing (z : A × A) : seam T (crossing T z) = z :=
  (seamHom T _ _).apply_symm_apply z

/-- Empty scope leaves no choice of side objects. -/
theorem seam_injective : Function.Injective (seam T) := by
  rintro ⟨a,b,f⟩ ⟨a',b',g⟩ h
  obtain rfl := (empty_side T false a).trans (empty_side T false a').symm
  obtain rfl := (empty_side T true b).trans (empty_side T true b').symm
  have he : f = g := Iso.ext ((seamHom T _ _).injective h)
  cases he
  rfl

/-- Before passing to components the comparison varies over the entire product. -/
def seamEquiv : Ordinary T ≃ A × A where
  toFun := seam T
  invFun := crossing T
  left_inv a := seam_injective T (seam_crossing T (seam T a))
  right_inv := seam_crossing T

/-- The pullback of the local groupoids still has only invertible arrows. -/
theorem invertible {a b : Ordinary T} (g : a ⟶ b) : IsIso g :=
  (CategoricalPullback.isIso_iff _ _ g).mpr ⟨inferInstance, inferInstance⟩

end SHIGURE.Ariadne.RoundTrip
