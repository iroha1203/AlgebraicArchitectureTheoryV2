import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorColumnTest
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerProtocol

/-! # A non-surjective tower following Theorem 13.5 -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
namespace Test

/-- Take the doubling transition in all degrees, with zero differentials. -/
def twice (n : ℕ) : levels (n+1) ⟶ levels n :=
  CochainComplex.ofHom _ _ (fun _ => Limits.zero_comp)
    _ _ (fun _ => Limits.zero_comp)
    (fun _ => ModuleCat.ofHom (doubling ℤ n)) (fun _ => by simp)

/-- The transition already misses one in degree zero. -/
theorem misses_one : ¬ Function.Surjective ((twice 0).f 0) := by
  intro h
  obtain ⟨x,hx⟩ := h (1 : ℤ)
  change doubling ℤ 0 x = 1 at hx
  rw [doubling_apply] at hx
  generalize (show ℤ from x) = y at hx
  omega

/-- The differential on the product is identically zero. -/
theorem twice_zero (i : ℤ) (x : Terms levels twice (i-1)) :
    productD levels twice (i-1) i x = 0 := by
  have hd (j k : ℤ) (e : j+1 = k) (n : ℕ) : (levels n).d j k = 0 := by
    subst k
    exact CochainComplex.of_d _ _ (fun _ => Limits.zero_comp) _
  funext n
  rw [productD_apply,hd _ _ (sub_add_cancel i 1)]
  rfl

/-- The alternating sequence occurs as a genuine total cocycle. -/
def alternatingPair (i : ℤ) : Closed (totalComplex levels twice) i :=
  ⟨((0 : Terms levels twice i),alternating), (closed_iff _ _ _ _).mpr
    ⟨map_zero _,(map_zero _).trans (twice_zero _ _).symm⟩⟩

end Test

end SHIGURE.Milnor
