import Formal.SHIGURE.Part5.Transport.ReductLineArrow
import Formal.SHIGURE.Part5.Transport.ReductSquare
import Formal.SHIGURE.Part5.Transport.ReductSpecifiedNormal

/-!
# 構成14.10c　二元体への可換式の適用

## Implementation notes

逆元の異なる二つの不許容な記録の間の射について、二つの関手の作用を比較する。
同じ制限関手を正規形にも適用する。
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
open PolynomialSupportedTerminals.OmittedLawQuotient
open RichProperWholeFixture
namespace Lines

/-- 全構造を比較する場合の係数正方形。 -/
theorem all :
    letI := allGroupoid (source ℤ)
    letI := allGroupoid (target ℤ)
    letI := allGroupoid (source (ZMod 2))
    letI := allGroupoid (target (ZMod 2))
    restrictAll plan (source ℤ) (target ℤ) ⋙
      allFunctor (target ℤ) (target (ZMod 2)) properReduction =
    allFunctor (source ℤ) (source (ZMod 2)) properReduction ⋙
      restrictAll plan (source (ZMod 2)) (target (ZMod 2)) :=
  all_square plan _ _ _ _ properReduction

/-- 関手の一致から個別の射に対する作用の一致を取り出す。 -/
private theorem same_map {C D : Type} [Category.{0} C] [Category.{0} D]
    {L M : C ⥤ D} (e : L = M) {x y : C} (f : x ⟶ y) : HEq (L.map f) (M.map f) := by
  subst M
  rfl

/-- 不許容の記録間の射にも制限関手の係数正方形を適用できる。 -/
theorem commute :
    letI := rawGroupoid _ _ (source ℤ)
    letI := rawGroupoid _ _ (target ℤ)
    letI := rawGroupoid _ _ (source (ZMod 2))
    letI := rawGroupoid _ _ (target (ZMod 2))
    let L := restrictRaw plan (source ℤ) (target ℤ) stable ⋙
      rawFunctor _ _ (target ℤ) (target (ZMod 2)) properReduction
    let M := rawFunctor _ _ (source ℤ) (source (ZMod 2)) properReduction ⋙
      restrictRaw plan (source (ZMod 2)) (target (ZMod 2)) stable
    let f : entry (-1) ⟶ entry 3 := ⟨_,arrow⟩
    HEq (L.map f) (M.map f) := by
  letI := rawGroupoid _ _ (source ℤ)
  letI := rawGroupoid _ _ (target ℤ)
  letI := rawGroupoid _ _ (source (ZMod 2))
  letI := rawGroupoid _ _ (target (ZMod 2))
  intro L M f
  have e : L = M := raw_square plan _ _ _ _ properReduction stable
  exact same_map e f

/-- 同じ関手が許容記録の正規形の制限を与える。 -/
theorem allowed :
    letI := rawGroupoid _ _ (source ℤ)
    letI := rawGroupoid _ _ (target ℤ)
    Restriction.select plan ℤ ⋙ embed (target ℤ) =
      embed (source ℤ) ⋙ restrictRaw plan (source ℤ) (target ℤ) stable :=
  embed_select plan (source ℤ) (target ℤ) stable

end Lines

end Reduct
end SHIGURE.Transport.Constraint
