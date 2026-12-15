import Formal.SHIGURE.Part4.HomologicalFoundations.DerivedLimit
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The cohomology of the two-term shift complex (Appendix C.4)

Implementation notes. The complex has the product in degrees zero and one.
Using the cycle comparison in degree zero and the opcycle comparison in
degree one avoids noncanonical choices of representatives.
-/

noncomputable section
namespace SHIGURE.CountableTower.Tower

open CategoryTheory
universe u v
variable {R : Type u} [CommRing R] (A : Tower.{u,v} R)

/-- The graded modules of the C.4 shift complex. -/
def shiftTerm : ℕ → ModuleCat.{v} R
  | 0 | 1 => ModuleCat.of R A.Sections
  | _+2 => ModuleCat.of R PUnit

/-- The only possibly nonzero differential in C.4 is Φ. -/
def shiftD : ∀ i, A.shiftTerm i ⟶ A.shiftTerm (i+1)
  | 0 => ModuleCat.ofHom A.phi
  | _+1 => 0

/-- C.4 as a cochain complex of modules. -/
def shiftComplex : CochainComplex (ModuleCat.{v} R) ℕ :=
  CochainComplex.of A.shiftTerm A.shiftD (fun i => by
    change A.shiftD i ≫ 0 = 0
    simp)

/-- Degree zero identifies with the compatible families of the tower. -/
def shiftH0 :
    A.shiftComplex.homology 0 ≅ (derivedLimit R 0).obj A := by
  let S := A.shiftComplex.sc' 0 0 1
  refine A.shiftComplex.homologyIsoSc' 0 0 1
    ((ComplexShape.up ℕ).prev_eq_self' 0 (fun i => Nat.succ_ne_zero i))
    ((ComplexShape.up ℕ).next_eq' rfl) ≪≫ ?_
  have h : S.f = 0 := by
    change A.shiftComplex.d 0 0 = 0
    exact A.shiftComplex.shape 0 0 (Nat.succ_ne_zero 0)
  exact S.leftHomologyIso.symm ≪≫ (S.cyclesIsoLeftHomology h).symm ≪≫
    S.moduleCatCyclesIso

/-- Degree one identifies with the obstruction classes. -/
def shiftH1 :
    A.shiftComplex.homology 1 ≅ (derivedLimit R 1).obj A := by
  let S := A.shiftComplex.sc' 0 1 2
  refine A.shiftComplex.homologyIsoSc' 0 1 2
    ((ComplexShape.up ℕ).prev_eq' rfl) ((ComplexShape.up ℕ).next_eq' rfl) ≪≫ ?_
  have h : S.g = 0 := by
    change A.shiftComplex.d 1 2 = 0
    exact CochainComplex.of_d _ _ _ 1
  exact S.rightHomologyIso.symm ≪≫ (S.opcyclesIsoRightHomology h).symm ≪≫
    S.moduleCatOpcyclesIso

/-- Higher cohomology vanishes because the middle module is already zero. -/
theorem shiftHigher (n : ℕ) : Limits.IsZero (A.shiftComplex.homology (n+2)) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
  intro x
  haveI : Subsingleton ((A.shiftComplex.sc (n+2)).X₂) :=
    inferInstanceAs (Subsingleton PUnit)
  exact fun _ => ⟨0, Subsingleton.elim _ _⟩

end SHIGURE.CountableTower.Tower
