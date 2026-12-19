import Formal.SHIGURE.Part5.Transport.CompatibilityExternalEquality
import Formal.SHIGURE.Part5.Transport.CompatibilityFixedMarks

/-!
# 構成14.10c　許容記録と固定部分の同定

## Implementation notes

許容記録の固定同定を係数関手で送ったものと、意味図式上で両端の表示を揃えたものを比較する。
後者には第8章の支持を使った宣言制限をそのまま適用できる。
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
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open Restriction PolynomialIndexedNativeComparisons
namespace Compatibility
variable [Algebra k R] [Algebra k S] [Algebra k U]
open CategoryTheory.Functor
variable {D : Input k} {K : Type*} [Category K] (i : K ⥤ D.shape.Execution)

/-- 意味図式の固定部分の同定は実際の関手像を両端で読み替えたもの。 -/
theorem external_image {x y : Native D R} (α : i ⋙ diagram D x ≅ i ⋙ diagram D y)
    (b : R →ₐ[k] S) :
    HEq (External.changeIso i α b) (isoWhiskerRight α (totalFunctor b.toRingHom)) := by
  obtain ⟨_,a⟩ := execution D b x
  obtain ⟨_,c⟩ := execution D b y
  exact conjugate _ ⟨_,left _ i a⟩ ⟨_,left _ i c⟩

/-- 許容記録と独立な固定部分との同定について、固定先の表示を除けば同じ係数変更となる。 -/
theorem admitted_image (x : Admitted D R) {y : Native D R}
    (α : (Constraint.select D i R).obj x ≅ i ⋙ diagram D y) (b : R →ₐ[k] S) :
    HEq ((selectIso D i b).app x ≪≫ isoWhiskerRight α (totalFunctor b.toRingHom))
      (External.changeIso (x := (realize D R).obj ((forget D R).obj x)) i α b) :=
  (fixed_map D i α b).trans (external_image i
    (x := (realize D R).obj ((forget D R).obj x)) α b).symm


end Compatibility
end SHIGURE.Transport.Constraint
