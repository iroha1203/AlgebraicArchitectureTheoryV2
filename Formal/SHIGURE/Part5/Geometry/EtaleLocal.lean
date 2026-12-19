import Formal.SHIGURE.Part5.Geometry.EtaleEvaluate
import Formal.SHIGURE.Part5.Geometry.EtaleUnits

/-!
# 補題D.1　幾何点での単元判定と局所性

## Implementation notes

余極限の元の評価が非零なら、その代表の基本開に細分して逆元を得る。極大イデアルの一意性を別に示す必要がないように、和が 1 となる二元で局所性を検査する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

variable [IsSepClosed Ω]

/-- 補題D.1 の余極限の元が単元であることの幾何点による判定。 -/
theorem unit_iff (s : strictRing x) : IsUnit s ↔ toField x s ≠ 0 := by
  refine ⟨fun h => (h.map (toField x)).ne_zero, ?_⟩
  obtain ⟨U,y,a,rfl⟩ := exists_section x s
  rw [toField_sectionGerm]
  intro ha
  obtain ⟨V,f,z,e,h⟩ := exists_unit x y a ha
  rw [← e, ← sectionGerm_res]
  exact h.map (sectionGerm x z)

/-- 補題D.1 の近傍の関数環の余極限は局所環である。 -/
instance local_strictRing : IsLocalRing (strictRing x) where
  toNontrivial := (toField x).domain_nontrivial
  isUnit_or_isUnit_of_add_one {a b} h := by
    rw [unit_iff, unit_iff]
    by_cases ha : toField x a = 0
    · have e := congrArg (toField x) h
      rw [map_add, ha, zero_add, map_one] at e
      exact Or.inr (e ▸ one_ne_zero)
    · exact Or.inl ha

/-- 補題D.1 の極大イデアルは、指定した幾何点で消える芽からなる。 -/
theorem ker_toField :
    RingHom.ker (toField x) = IsLocalRing.maximalIdeal (strictRing x) := by
  ext s
  rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  simp [unit_iff]

end SHIGURE.SmallEtale
