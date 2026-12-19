import Formal.SHIGURE.Part5.Transport.ReductTerms
import Formal.SHIGURE.Part5.Transport.IntertwiningUnitRestriction
import Formal.SHIGURE.Part5.Transport.IntertwiningRestriction

/-!
# 構成14.10c　逆元欄と全特殊化の判定

## Implementation notes

支持が単元式の全座標を残すので、元の翻訳添字のまま逆元の成否を両方向に読み戻せる。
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

variable {D : Input k} (C : Plan D)

/-- 未検査の全ての記録の各特殊化で、逆元欄の正しさを保存かつ反映する。 -/
theorem units_select (x : Raw D R) (b : R →ₐ[k] S) :
    units (rawMap (smaller C) b (rawSelect C x)) ↔ units (rawMap D b x) :=
  let A := C.atIndex x.index
  unit_restriction (D.spec x.index) A.names A.trees A.closed A.sorts A.totals A.quantities
    A.extra A.units x.data x.inverse b

/-- 構造の比較を与えれば、逆元の各特殊化の照合は制限前の判定から従う。
ここでの十分条件は、逆元欄の正しい全構造比較に対する許容性の不変性である。
指定した射だけについての定義8.1(3) の不変性からは従わない。 -/
theorem qualified {x y : Raw D R} {f : Label D R x.index y.index}
    (hi : ∀ {A : Type u} [CommRing A] [Algebra k A] {a b : Raw (smaller C) A}
      {l : Label (smaller C) A a.index b.index}, Matches (selected C) a b l → units a → units b →
        (valid (smaller C) a ↔ valid (smaller C) b))
    (h : Corresponds (original C) x y f)
    (g : Matches (selected C) (rawSelect C x) (rawSelect C y) (labelSelect C f)) :
    Corresponds (selected C) (rawSelect C x) (rawSelect C y) (labelSelect C f) :=
  corresponds_of_invariant hi g fun b =>
    (units_select C x b).trans (((h.2 b).1).trans (units_select C y b).symm)

end Reduct
end SHIGURE.Transport.Constraint
