import Formal.SHIGURE.Part5.Transport.ReductProper
import Formal.SHIGURE.Part5.Transport.ReductSquare
import Formal.SHIGURE.Part5.Transport.ReductCoefficients
import Formal.SHIGURE.Part5.Transport.ReductNormal

/-!
# 構成14.10c　誤記を含む記録の比較の可換式

## Implementation notes

正規形ではない記録そのものに対して、両方向の原始構造の比較、逆元の正しさの照合、
係数変更と宣言制限をそれぞれ検査する。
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
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct
variable [Algebra k R] [Algebra k S] [Algebra k U]

open Restriction.Example RichProperWholeFixture PolynomialIndexedProperContextExample
namespace Fixture

/-- 元の許容部分集合にも属さない。 -/
theorem invalid : ¬ valid (single finiteSpec) bad :=
  fun h => wrong ((units_select proper bad properReduction).mpr (units_of_valid
    (valid_map _ properReduction h)))

/-- 原始構造、辺、固定名と値は逆元欄の変更で変わらない。 -/
private theorem retain {x y : Raw (single finiteSpec) ℤ}
    (p : finiteSpec.UnitName → ℤ) (q : finiteSpec.UnitName → ℤ)
    {l : Label (single finiteSpec) ℤ x.index y.index}
    (h : Forward (original proper) x y l) :
    Forward (original proper) ⟨x.index,x.data,p⟩ ⟨y.index,y.data,q⟩ l :=
  ⟨h.primitive,h.square,h.source,h.target,h.fixed,h.parameter⟩

/-- 同じ構造の比較があっても、元の記録の逆元は誤っている。 -/
theorem structural_only :
    Matches (original proper) good bad (normalLabel (single finiteSpec) (𝟙 record)) ∧
    ¬ Corresponds (original proper) good bad (normalLabel (single finiteSpec) (𝟙 record)) :=
  ⟨⟨retain good.inverse (fun _ => 0) before.1.1,
    retain (fun _ => 0) good.inverse before.1.2⟩,
    fun h => invalid ((invariant h).mp ((normal _ _).symm record).property)⟩

/-- 不許容の記録自体の比較を宣言制限と係数変更で移す。 -/
theorem bad_after :
    Corresponds (selected proper)
      (rawMap (smaller proper) properReduction (rawSelect proper bad))
      (rawMap (smaller proper) properReduction (rawSelect proper bad))
      (labelSelect proper ((normalLabel (single finiteSpec) (𝟙 record)).map
        properReduction.toRingHom)) := by
  rw [labelSelect_map]
  have m : Matches (original proper) bad bad (normalLabel (single finiteSpec) (𝟙 record)) :=
    ⟨retain (fun _ => 0) (fun _ => 0) before.1.1,retain (fun _ => 0) (fun _ => 0) before.1.2⟩
  exact corresponds_map properReduction ⟨structural proper m, fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

/-- 同じ誤りは構造比較だけでは検出できない。制限と特殊化の後にもこの差が残る。 -/
theorem separated :
    Matches (selected proper)
      (rawMap (smaller proper) properReduction (rawSelect proper good))
      (rawMap (smaller proper) properReduction (rawSelect proper bad))
      (labelSelect proper ((normalLabel (single finiteSpec) (𝟙 record)).map
        properReduction.toRingHom)) ∧
    ¬ Corresponds (selected proper)
      (rawMap (smaller proper) properReduction (rawSelect proper good))
      (rawMap (smaller proper) properReduction (rawSelect proper bad))
      (labelSelect proper ((normalLabel (single finiteSpec) (𝟙 record)).map
        properReduction.toRingHom)) := by
  rw [labelSelect_map]
  exact ⟨matches_map properReduction (structural proper structural_only.1),rejected _⟩

end Fixture

end Reduct
end SHIGURE.Transport.Constraint
