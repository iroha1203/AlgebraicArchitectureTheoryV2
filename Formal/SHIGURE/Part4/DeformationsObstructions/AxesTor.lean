import Formal.SHIGURE.Part4.DeformationsObstructions.AxesKoszul
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# First Tor and a common solution at the same point (Example 12.10)

Implementation notes. Identify the cohomology on the free Koszul resolution
before restricting scalars to the field. Nonvanishing is detected already
on the polynomial module, without a choice of basis.
-/

noncomputable section
namespace SHIGURE.LawIntersection.Axes
open Polynomial CategoryTheory DerivedTensor Koszul

universe u
variable (k : Type u) [Field k]

/-- Tensoring the free resolution by the same quotient gives the
two-term model whose differential was computed in Example 12.10. -/
def reducedIso :
    model (quotientResolution [(X : k[X])] (regular k)) (factor (origin k)) ≅ reduced k := by
  unfold model
  rw [quotientResolution_complex]
  exact tensorIso _ _

/-- The first homology is the whole first term, the second term being zero. -/
def reducedHomology : (reduced k).homology 1 ≅ factor (origin k) :=
  (reduced k).isoHomologyι 1 0 (by simp) (differential k) ≪≫
    ((reduced k).pOpcyclesIso 2 1 (by simp) ((higher k 0).eq_of_src _ _)).symm ≪≫
    topTerm k

/-- The first Tor is the residue module over the polynomial ring. -/
def selfTor : tor (factor (origin k)) (factor (origin k)) 1 ≅ factor (origin k) :=
  torIso (quotientResolution [(X : k[X])] (regular k)) _ 1 ≪≫
    (HomologicalComplex.homologyFunctor _ _ 1).mapIso (reducedIso k) ≪≫
    reducedHomology k

/-- Over the ground field this is the one-dimensional vector space k. -/
def selfTorField :
    (ModuleCat.restrictScalars (algebraMap k k[X])).obj
      (tor (factor (origin k)) (factor (origin k)) 1) ≅ ModuleCat.of k k :=
  (ModuleCat.restrictScalars (algebraMap k k[X])).mapIso (selfTor k) ≪≫
    (LinearEquiv.toModuleIso <|
      @AddEquiv.toLinearEquiv _ _ _ _ _ _
        (((ModuleCat.restrictScalars (algebraMap k k[X])).obj (factor (origin k))).isModule) _
        (residue k).toLinearEquiv.toAddEquiv (by
          intro r x
          change k[X] ⧸ origin k at x
          change residue k (algebraMap k k[X] r • x) = r • residue k x
          rw [IsScalarTower.algebraMap_smul, map_smul]))

/-- The first Tor is nonzero for every field. -/
theorem self_nonzero : ¬ Limits.IsZero (tor (factor (origin k)) (factor (origin k)) 1) := by
  intro hz
  have h := ModuleCat.subsingleton_of_isZero ((selfTor k).isZero_iff.mp hz)
  haveI : Subsingleton (k[X] ⧸ origin k) := h
  exact zero_ne_one ((residue k).symm.injective (Subsingleton.elim _ _))

/-- A common solution and failure of the classical comparison occur together. -/
theorem point_and_tor :
    point k (Ideal.Quotient.mk _ X) = 0 ∧ ¬ QuasiIso (comparison (origin k) (origin k)) :=
  ⟨by rw [point_mk, eval_X], fun h => self_nonzero k ((comparison_iff _ _).mp h 0)⟩

end SHIGURE.LawIntersection.Axes
