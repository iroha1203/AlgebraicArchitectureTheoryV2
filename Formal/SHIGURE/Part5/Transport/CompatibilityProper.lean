import Formal.SHIGURE.Part5.Transport.CompatibilityCandidate
import Formal.SHIGURE.Part5.Transport.RestrictionProper
import Formal.SHIGURE.Part5.Transport.CompatibilityEndpoints
import Formal.SHIGURE.Part5.Transport.CompatibilityFixed

/-!
# 構成14.10c　観測を除く宣言制限の標準比較

## Implementation notes

二頂点の実例における個々の同定と支持を検査する。二元体に移しても、宣言制限では
外した観測を使えない。全生記録上の制限の存在はここでは使わない。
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
open Restriction.Example RichProperWholeFixture
namespace Example

/-- 関手の等式を一つの対象で読む。 -/
private theorem at_object {A B : Type*} [Category A] [Category B] {F G : A ⥤ B}
    {i : F ≅ G} {h : F = G} (e : i = eqToIso h) (x : A) :
    i.app x = eqToIso (Functor.congr_obj h x) := by
  subst G
  rw [e]
  rfl

/-- 非平坦な係数変更を含む二経路で、許容記録での比較は同じ成分の等式。 -/
theorem actual :
    component = eqToIso reduced :=
  at_object (candidate proper properReduction) record

/-- この計算に使える保持座標の正例。 -/
theorem kept :
    (↑(MvPolynomial.X parameterCoordinate : MvPolynomial finiteSpec.Coordinate ℤ).vars :
      Set finiteSpec.Coordinate) ⊆ retainedDiagramCoordinates finiteSpec
        (proper.atIndex record.1).names := by
  simp only [MvPolynomial.vars_X, Finset.coe_singleton, Set.singleton_subset_iff]
  exact retained

/-- 同じ計算を外された観測の定数項に適用できない。 -/
theorem excluded :
    ¬ (↑(MvPolynomial.X omittedObservationCoordinate : MvPolynomial finiteSpec.Coordinate ℤ).vars :
      Set finiteSpec.Coordinate) ⊆ retainedDiagramCoordinates finiteSpec
        (proper.atIndex record.1).names := by
  simp only [MvPolynomial.vars_X, Finset.coe_singleton, Set.singleton_subset_iff]
  exact omitted

/-- 観測のある生成辺の両端を二元体に移す比較も同じ等式に由来する。 -/
theorem both :
    let D := single finiteSpec
    let e : D.shape.Edge := ⟨false,true,OneEdge.step⟩
    ∃ h : (reading D properReduction).admitted ⋙ meaning D (ZMod 2) e =
      meaning D ℤ e ⋙ mapChanges (totalFunctor properReduction.toRingHom),
      endpoints D e properReduction = eqToIso h :=
  meaning_eq (single finiteSpec) ⟨false,true,OneEdge.step⟩ properReduction

end Example


end Compatibility
end SHIGURE.Transport.Constraint
