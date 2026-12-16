import Formal.SHIGURE.Part4.Ariadne.BlocksColumns

/-! # A linear section chosen from generating columns in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Blocks
open Module
universe u v w t
variable {k : Type u} [Field k] {X : Type v} {V : Type w}
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
  {I : Type t} (D : X →ₗ[k] V) (b : Basis I k X)

/-- Record the linear map and its exact domain, the image of the internal map. -/
structure Section (D : X →ₗ[k] V) where
  /-- The chosen primitive of each image vector. -/
  lift : LinearMap.range D →ₗ[k] X
  /-- It maps back to the given vector. -/
  right : ∀ y, D (lift y) = y.val

/-- A right inverse taking every selected column to the corresponding source vector. -/
theorem section_from_columns :
    ∃ (s : Section D) (J : Type t) (f : J → I) (c : Basis J k (LinearMap.range D)),
      Function.Injective f ∧ ∀ j, c j = D.rangeRestrict (b (f j)) ∧ s.lift (c j) = b (f j) := by
  obtain ⟨J, f, c, hf, hc⟩ := columns D b
  let l : LinearMap.range D →ₗ[k] X := c.constr k (b ∘ f)
  have hl (j : J) : l (c j) = b (f j) := c.constr_basis k _ j
  have h : D.comp l = (LinearMap.range D).subtype := by
    apply c.ext
    intro j
    rw [LinearMap.comp_apply, hl]
    exact congrArg Subtype.val (hc j).symm
  exact ⟨⟨l, fun y => LinearMap.congr_fun h y⟩, J, f, c, hf, fun j => ⟨hc j, hl j⟩⟩

/-- Use a single column choice for all permission sets. -/
def fromBasis : Section D := (section_from_columns D b).choose

/-- The chosen inverse still comes from distinct source basis columns. -/
theorem fromBasis_spec :
    ∃ (J : Type t) (f : J → I) (c : Basis J k (LinearMap.range D)),
      Function.Injective f ∧ ∀ j, c j = D.rangeRestrict (b (f j)) ∧
        (fromBasis D b).lift (c j) = b (f j) :=
  (section_from_columns D b).choose_spec

end SHIGURE.Ariadne.Blocks
