import Formal.SHIGURE.Part4.Ariadne.FiberActualData
import Formal.SHIGURE.Part5.Diagnostics.ThreeMap
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedBase

/-! # The numerical target of §21.9 as the two equations of Theorem 16.20

## Implementation notes

Place degrees 1, 2 and 3 of the repair complex in degrees 0, 1 and 2
of the three-term diagnostic complex. The specified value is the actual
target edge correction. The closed element has the negative sign in
the repair equation. This truncation deliberately keeps no target label
in degree minus one.
-/

noncomputable section
namespace SHIGURE.Ariadne.Conservation.Target
open CategoryTheory Recovery
universe u
variable {C D : CochainComplex Ab.{u} ℕ} {δ : C.X 2}
  (F : C ⟶ D) (z : C.d 2 3 δ = 0) (k : Object D (F.f 2 δ))
open SHIGURE.Diagnostic

/-- The part of the repair complex that records the numerical correction,
its defect and the three-cell test, with the original additive carriers. -/
def short (C : CochainComplex Ab.{u} ℕ) : ShortComplex (ModuleCat.{u} ℤ) where
  X₁ := ModuleCat.of ℤ (C.X 1)
  X₂ := ModuleCat.of ℤ (C.X 2)
  X₃ := ModuleCat.of ℤ (C.X 3)
  f := ModuleCat.ofHom (C.d 1 2).hom.toIntLinearMap
  g := ModuleCat.ofHom (C.d 2 3).hom.toIntLinearMap
  zero := ModuleCat.hom_ext (LinearMap.ext fun a => ConcreteCategory.congr_hom (C.d_comp_d 1 2 3) a)

/-- The native cochain map acts on the three retained terms. -/
def shortMap : short C ⟶ short D where
  τ₁ := ModuleCat.ofHom (F.f 1).hom.toIntLinearMap
  τ₂ := ModuleCat.ofHom (F.f 2).hom.toIntLinearMap
  τ₃ := ModuleCat.ofHom (F.f 3).hom.toIntLinearMap
  comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun a => ConcreteCategory.congr_hom (F.comm 1 2) a)
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun b => ConcreteCategory.congr_hom (F.comm 2 3) b)

/-- The integer-indexed comparison for applying Theorem 16.20. -/
def map : Three.complex (short C) ⟶ Three.complex (short D) :=
  Three.map (shortMap F)

/-- Its zero-degree component is precisely the map on edge corrections. -/
theorem map_zero_apply (a : C.X 1) : (map F).f 0 a = F.f 1 a := rfl

/-- The first differential is the original degree-one differential. -/
theorem differential (a : C.X 1) :
    (Three.complex (short C)).d 0 1 a = C.d 1 2 a := by
  rw [Three.d_zero]
  rfl

/-- The desired differential value in the strict numerical problem. -/
def signed (z : C.d 2 3 δ = 0) :
    LinearMap.ker ((Three.complex (short C)).d 1 2).hom :=
  ⟨-δ, by
    rw [LinearMap.mem_ker, Three.d_one]
    change C.d 2 3 (-δ) = 0
    rw [map_neg, z, neg_zero]⟩

/-- A specified target repair satisfies the compatibility condition of Theorem 16.20. -/
theorem compatible : (Three.complex (short D)).d 0 1 k.value = (map F).f 1 (signed z).val := by
  rw [differential]
  change D.d 1 2 k.value = F.f 2 (-δ)
  rw [map_neg]
  exact k.law

/-- Strict numerical answers retain both equalities of the original complex. -/
abbrev Exact := {a : C.X 1 // C.d 1 2 a = -δ ∧ F.f 1 a = k.value}

/-- The two solution sets agree on the edge correction itself. -/
def exactSolutions : Exact F k ≃ Specified.Solutions (map F) (signed z) k.value where
  toFun a := ⟨a.val, (differential a.val).trans a.property.1, a.property.2⟩
  invFun a := ⟨a.val, (differential a.val).symm.trans a.property.1, a.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The equivalence changes no numerical entry. -/
theorem exactSolutions_apply (a : Exact F k) : (exactSolutions F z k a).val = a.val := rfl

end SHIGURE.Ariadne.Conservation.Target
