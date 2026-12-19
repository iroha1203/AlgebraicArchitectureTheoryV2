import Formal.SHIGURE.Part5.Transport.ReductGraph
import Formal.SHIGURE.Part5.Transport.ReductPins
import Formal.SHIGURE.Part5.Transport.ReductEdges
import Formal.SHIGURE.Part5.Transport.ReductUnit

/-!
# 構成14.10c　全生記録に対する行列比較の制限

## Implementation notes

構造・状態・固定データを検査する比較が残ることを、許容条件や閉性を使わずに示す。
逆元欄の照合には各特殊化での単元条件を利用する。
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

variable {D : Input k} (C : Plan D) {x y : Raw D R} {f : Label D R x.index y.index}

omit [Algebra k R] in
/-- 保持する操作、量、生成辺と全固定名の保存。 -/
theorem forward (h : Forward (original C) x y f) :
    Forward (selected C) (rawSelect C x) (rawSelect C y) (labelSelect C f) where
  primitive := primitive C h.primitive
  square := square C h
  source := pins_source C h.source
  target := pins_target C h.target
  fixed := pins_fixed C h.fixed
  parameter := parameter C h

omit [Algebra k R] in
/-- 宣言の制限は両方向で全ての構造比較を保つ。 -/
theorem structural (h : Matches (original C) x y f) :
    Matches (selected C) (rawSelect C x) (rawSelect C y) (labelSelect C f) := by
  refine ⟨forward C h.1,?_⟩
  erw [← labelSelect_symm C f]
  exact forward C h.2

/-- 定義8.1の同一環内で逆元の正しい構造比較に対する許容性の不変性があれば、
任意の生記録の比較は逆元の判定も含めて制限できる。 -/
theorem qualified_select (hi : ∀ {A : Type u} [CommRing A] [Algebra k A] {a b : Raw (smaller C) A}
      {l : Label (smaller C) A a.index b.index}, Matches (selected C) a b l → units a → units b →
        (valid (smaller C) a ↔ valid (smaller C) b))
    (h : Corresponds (original C) x y f) :
    Corresponds (selected C) (rawSelect C x) (rawSelect C y) (labelSelect C f) :=
  qualified C hi h (structural C h.1)

end Reduct
end SHIGURE.Transport.Constraint
