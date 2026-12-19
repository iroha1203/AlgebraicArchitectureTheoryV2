import Formal.SHIGURE.Part5.Transport.ConstraintReading
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedCoefficients

/-!
# 構成14.10c　比較行列と逆行列の輸送

## Implementation notes

翻訳をまたぐ比較にも第8章の基底の抽出を適用する。成分の輸送と両向きの行列式を同時に示す。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
variable [Algebra k R] [Algebra k S] [Algebra k U] (D : Input k)

variable (b : R →ₐ[k] S) {x y : Record D R} (a : x ⟶ y) (v : D.shape.Vertex)

/-- 設定14.9(1) の全比較について、送った行列とその逆は元の行列と逆の係数変更になる。 -/
theorem comparison_matrices :
    let M := indexedCandidateBasis D.spec D.shape D.same D.original a v
    let N := indexedCandidateBasis D.spec D.shape D.same D.original
      ((comparisons D b).send a) v
    N = PolynomialBasisFamily.mapRing b.toRingHom M ∧
    N⁻¹ = PolynomialBasisFamily.mapRing b.toRingHom M⁻¹ :=
  ⟨indexedCandidateCoefficientFunctor_basis D.spec D.shape D.same D.original b a v,
    indexedCandidateCoefficientFunctor_basis_inverse D.spec D.shape D.same D.original b a v⟩

/-- 基底の各成分に対する同じ写像。 -/
theorem comparison_entry :
    ∀ s i j, BasisEntryFormula b.toRingHom
      (indexedCandidateBasis D.spec D.shape D.same D.original ((comparisons D b).send a) v)
      (indexedCandidateBasis D.spec D.shape D.same D.original a v) s i j :=
  indexedCandidateCoefficientFunctor_basis_entry D.spec D.shape D.same D.original b a v

end SHIGURE.Transport.Constraint
