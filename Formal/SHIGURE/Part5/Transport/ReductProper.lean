import Formal.SHIGURE.Part5.Transport.ReductUnit
import Formal.SHIGURE.Part5.Transport.RestrictionProper

/-!
# 構成14.10c　実際の観測を外す制限と逆元の誤記

## Implementation notes

第8章の二頂点の図式で逆元だけを零に置き換える。宣言を外し二元体に特殊化しても
逆元の誤りを含む記録を正しい記録に比較できないことを確認する。
追加式に現れる状態座標は固定されていないため、ここでは個別の記録のみを検査する。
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

/-- 許容記録の全成分。 -/
def good : Raw (single finiteSpec) ℤ := underlying record

/-- 逆元だけを零とした同じ記録。 -/
def bad : Raw (single finiteSpec) ℤ := ⟨good.index,good.data,fun _ => 0⟩

/-- 宣言制限前の代表で、正しい記録の比較が実在する。 -/
theorem before :
    Corresponds (original proper) good good (normalLabel (single finiteSpec) (𝟙 record)) :=
  corresponds_normal _ _

/-- 制限後に二元体へ送られた正規形の原始構造と保持値を全て照合する。 -/
theorem after :
    Corresponds (selected proper)
      (rawMap (smaller proper) properReduction (rawSelect proper good))
      (rawMap (smaller proper) properReduction (rawSelect proper good))
      ((labelSelect proper (normalLabel (single finiteSpec) (𝟙 record))).map
        properReduction.toRingHom) := by
  have h := corresponds_normal (selected proper) ((Restriction.select proper ℤ).map (𝟙 record))
  rw [normalLabel_select] at h
  have e : underlying ((Restriction.select proper ℤ).obj record) = rawSelect proper good :=
    normal_select proper record
  let P (x : Raw (smaller proper) ℤ) :=
    Corresponds (selected proper) x x (Label.identity (smaller proper) ℤ x.index)
  rw [normalLabel_id, labelSelect_identity] at h ⊢
  have u : P (rawSelect proper good) := (congrArg P e).mp h
  exact corresponds_map properReduction u

/-- 係数変更後にも制限済みの正しい逆元欄が残る。 -/
theorem correct : units (rawMap (smaller proper) properReduction (rawSelect proper good)) :=
  (units_select proper good properReduction).mpr (units_of_valid
    (valid_map _ properReduction ((normal (single finiteSpec) ℤ).symm record).property))

/-- 制限で観測を落としても零の逆元は誤りである。 -/
theorem wrong : ¬ units (rawMap (smaller proper) properReduction (rawSelect proper bad)) := by
  intro h
  have e := ((units_select proper bad properReduction).mp h) ()
  change properReduction 0 * _ = 1 at e
  rw [map_zero, zero_mul] at e
  exact zero_ne_one e

/-- 任意の比較行列を許しても、正しい欄から誤った欄への比較は得られない。 -/
theorem rejected (l : Label (smaller proper) (ZMod 2) good.index bad.index) :
    ¬ Corresponds (selected proper)
      (rawMap (smaller proper) properReduction (rawSelect proper good))
      (rawMap (smaller proper) properReduction (rawSelect proper bad)) l :=
  fun h => wrong ((units_iff h).mp correct)

end Fixture

end Reduct
end SHIGURE.Transport.Constraint
