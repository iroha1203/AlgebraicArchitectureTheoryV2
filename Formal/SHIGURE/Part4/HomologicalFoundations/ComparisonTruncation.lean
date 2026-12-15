import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonLow
import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonChange
import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentKProjective

/-!
# The canonical good truncation of the cotangent complex (C.1)

Apply the standard truncation functor to the chain comparison extended
to integer degrees. It is a quasi-isomorphism on the retained half-line.
The comparison target is already concentrated in the two required degrees.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory CategoryTheory.Limits Algebra
universe u w
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The two-term complex of (C.1) in integer degrees. -/
abbrev standard := Conormal.cochain (presentation A 0)

/-- The comparison from the full complex in cohomological grading. -/
abbrev comparison : cochain A ⟶ standard A :=
  HomologicalComplex.extendMap (compareStandard A) ComplexShape.embeddingDownNat

/-- Vanishing below degree −1 for the actual two-term complex. -/
theorem standard_support : (standard A).IsStrictlyGE (-1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -((n+2 : ℕ) : ℤ) := ⟨(-i-2).toNat, by omega⟩
  apply IsZero.of_iso _ ((Conormal.complex (presentation A 0)).extendXIso
    ComplexShape.embeddingDownNat (i := n+2) rfl)
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim (α := PUnit.{u+1}) _ _

/-- The full comparison is a quasi-isomorphism in every retained degree. -/
theorem comparison_at (i : ℤ) (hi : -1 ≤ i) : QuasiIsoAt (comparison A) i := by
  obtain rfl | rfl | h : i = -1 ∨ i = 0 ∨ 0 < i := by omega
  · exact (HomologicalComplex.quasiIsoAt_extendMap_iff (compareStandard A)
      ComplexShape.embeddingDownNat (j := 1) (hj' := rfl)).mpr (compareStandard_at_one A)
  · exact (HomologicalComplex.quasiIsoAt_extendMap_iff (compareStandard A)
      ComplexShape.embeddingDownNat (j := 0) (hj' := rfl)).mpr (compareStandard_at_zero A)
  · rw [quasiIsoAt_iff_exactAt _ _ ((cochain A).exactAt_of_isLE 0 i h)]
    exact (standard A).exactAt_of_isLE 0 i h

/-- Applying the good truncation functor makes the comparison a quasi-isomorphism. -/
theorem truncation_quasiIso :
    QuasiIso (CochainComplex.truncGEMap (comparison A) (-1)) := by
  rw [CochainComplex.quasiIso_truncGEMap_iff]
  exact comparison_at A

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- Comparison 1 of Appendix C.1 for the standard presentation. -/
def standardIso :
    DerivedCategory.Q.obj ((cochain A).truncGE (-1)) ≅ DerivedCategory.Q.obj (standard A) := by
  letI := truncation_quasiIso A
  letI := standard_support A
  exact asIso (DerivedCategory.Q.map (CochainComplex.truncGEMap (comparison A) (-1))) ≪≫
    (DerivedCategory.Q.mapIso (asIso ((standard A).πTruncGE (-1)))).symm

end SHIGURE.Cotangent
