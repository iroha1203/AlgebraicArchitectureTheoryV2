import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisFamilies
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingFixedData

/-! # Both endpoint bases fixing the original shared closed vocabulary -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  {K : Signature.{u}} {ρ : K.SortType → ℕ} {i : Interpretation T₀ T₁}

/-- Both basis families are the identity on every sort of the shared fixed signature. -/
def movingBasisSubgroup (D : MovingFixedData R i m n K ρ) :
    Subgroup (PolynomialBasisFamily R m × PolynomialBasisFamily R n) where
  carrier g :=
    (∀ s, g.1 (D.sourceNames.val.onSort s) = 1) ∧
    (∀ s, g.2 (D.targetNames.val.onSort s) = 1)
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    constructor
    · intro s
      change a.1 _ * b.1 _ = 1
      rw [ha s, hb s, one_mul]
    · intro s
      change a.2 _ * b.2 _ = 1
      rw [ha' s, hb' s, one_mul]
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    constructor
    · intro s
      change (a.1 _)⁻¹ = 1
      rw [ha s, inv_one]
    · intro s
      change (a.2 _)⁻¹ = 1
      rw [ha' s, inv_one]

/-- The acting group retains independent source and target bases and their fixed sorts. -/
abbrev MovingBasisGroup (D : MovingFixedData R i m n K ρ) := movingBasisSubgroup D

namespace MovingBasisGroup

/-- The source basis is literally the identity on every shared source sort. -/
theorem source_fixed (D : MovingFixedData R i m n K ρ) (g : MovingBasisGroup D)
    (s : K.SortType) : g.val.1 (D.sourceNames.val.onSort s) = 1 := g.property.1 s

/-- The target basis fixes every shared target sort, independently of the source. -/
theorem target_fixed (D : MovingFixedData R i m n K ρ) (g : MovingBasisGroup D)
    (s : K.SortType) : g.val.2 (D.targetNames.val.onSort s) = 1 := g.property.2 s

end MovingBasisGroup
end SHIGURE.PolynomialRealizations
