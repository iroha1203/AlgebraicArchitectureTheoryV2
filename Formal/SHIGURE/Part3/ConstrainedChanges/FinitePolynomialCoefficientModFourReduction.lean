import Mathlib.Algebra.Algebra.Hom
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # The nonflat coefficient map from residues modulo four to residues modulo two -/

namespace SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients

open scoped BigOperators

/-- Reduce the actual coefficient ring modulo four further modulo two. -/
def modFourToModTwo : ZMod 4 →ₐ[ℤ] ZMod 2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toIntAlgHom

/-- The module structure is the one given by that same coefficient map. -/
abbrev modFourToModTwoAlgebra : Algebra (ZMod 4) (ZMod 2) :=
  modFourToModTwo.toRingHom.toAlgebra

/-- The nonzero element one of the residue module is killed by two.
Every scalar annihilated by two in the source acts by zero on the residue
module, so this relation cannot be trivial in the flatness criterion. -/
theorem modFourToModTwo_not_flat :
    letI := modFourToModTwoAlgebra
    ¬ Module.Flat (ZMod 4) (ZMod 2) := by
  letI := modFourToModTwoAlgebra
  intro flat
  have annihilator : ∀ a : ZMod 4, (2 : ZMod 4) * a = 0 → modFourToModTwo a = 0 := by
    decide
  have relation :
      ∑ i : Fin 1, (fun _ : Fin 1 => (2 : ZMod 4)) i •
        (fun _ : Fin 1 => (1 : ZMod 2)) i = 0 := by
    simpa only [Fin.sum_univ_one, Algebra.smul_def] using
      (show modFourToModTwo 2 * 1 = 0 from by decide)
  obtain ⟨n, scalars, vectors, expresses, killed⟩ :=
    Module.Flat.iff_forall_isTrivialRelation.mp flat relation
  have vanishes (j : Fin n) : scalars 0 j • vectors j = 0 := by
    have kill : (2 : ZMod 4) * scalars 0 j = 0 := by
      simpa only [Fin.sum_univ_one] using killed j
    rw [Algebra.smul_def]
    change modFourToModTwo (scalars 0 j) * vectors j = 0
    rw [annihilator _ kill, zero_mul]
  have one : (1 : ZMod 2) = ∑ j, scalars 0 j • vectors j := expresses 0
  exact one_ne_zero (one.trans (Finset.sum_eq_zero fun j _ => vanishes j))

end SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
