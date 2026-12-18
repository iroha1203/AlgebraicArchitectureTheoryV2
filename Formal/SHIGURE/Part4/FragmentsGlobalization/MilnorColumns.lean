import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorRepresentatives
import Formal.SHIGURE.Part4.FragmentsGlobalization.MilnorMap
import Formal.SHIGURE.Part4.HomologicalFoundations.TowerTotal

/-! # The signed cocycle equations of (13.3) -/

noncomputable section
namespace SHIGURE.Milnor
universe u v w t r z
open CategoryTheory HomologicalComplex CountableTower CountableTower.Tower
variable {R : Type u} [CommRing R]
  (D : ℕ → CochainComplex (ModuleCat.{v} R) ℤ) (r : ∀ n, D (n+1) ⟶ D n)

/-- Each integer degree of (13.3) has a pair of cochain components. -/
abbrev Terms (q : ℤ) := (degreeTower D r q).Sections

/-- Remove the transport in the second component while keeping its sign. -/
theorem second {i j : ℤ} (e : i = j) (z : Terms D r i) (y : Terms D r (i-1)) :
    reindexSections D r e z - productD D r (i-1) j y =
      reindexSections D r e (z - productD D r (i-1) i y) := by
  subst j
  rfl

/-- Reindexing does not change the zero test. -/
theorem reindex_zero {i j : ℤ} (e : i = j) (z : Terms D r i) :
    reindexSections D r e z = 0 ↔ z = 0 := by
  subst j
  rfl

/-- The two equations for being a cocycle in the total complex. -/
theorem closed_iff (i : ℤ) (z : TotalDegree D r i) :
    z ∈ Closed (totalComplex D r) i ↔
      productD D r i (i+1) z.1 = 0 ∧
      (degreeTower D r i).phi z.1 = productD D r (i-1) i z.2 := by
  change (totalComplex D r).d i (i+1) z = 0 ↔ _
  rw [totalComplex_d]
  change totalD D r i z = 0 ↔ _
  rw [totalD_apply,second,Prod.mk_eq_zero,reindex_zero,sub_eq_zero]

end SHIGURE.Milnor
