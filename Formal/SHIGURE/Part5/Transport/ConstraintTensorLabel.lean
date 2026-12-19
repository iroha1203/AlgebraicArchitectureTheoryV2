import Formal.SHIGURE.Part5.Transport.ConstraintTensorForget
import Formal.SHIGURE.Part5.Transport.IntertwiningRecovery

/-!
# 構成14.10c　テンソル条件を追加する前後の全比較ラベル

## Implementation notes

同じ翻訳と各頂点の同じ基底変換を両方向で送る。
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
open PolynomialIndexedNativeComparisons
namespace Tensor
open Intertwining
variable (D : Input k)

/-- 指定された翻訳の項の族をそのまま使う。 -/
def terms (t : Terms D) : Terms (input D) where
  term := @t.term
  represents := @t.represents

/-- 元の理論射を表す項は商から選べる。 -/
def chosen : Terms D where
  term a v := Quotient.out (D.original.theory.map a v).hom
  represents _ _ := Quotient.out_eq _

/-- 全ての比較行列を両方向に移す。 -/
def labels {i j : D.Index} :
    Label (input D) R i j ≃ Label D R i j where
  toFun f := ⟨f.arrow,f.basis⟩
  invFun f := ⟨f.arrow,f.basis⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 逆行列も同じ行列として読む。 -/
theorem labels_symm {i j : D.Index} (f : Label (input D) R i j) :
    labels D f.symm = (labels D f).symm := rfl

/-- 単位行列を保つ。 -/
theorem labels_id (i : D.Index) :
    labels D (Label.identity (input D) R i) = Label.identity D R i := rfl

/-- 積に関する全行列の一致。 -/
theorem labels_trans {i j l : D.Index} (f : Label (input D) R i j)
    (g : Label (input D) R j l) :
    labels D (f.trans g) = (labels D f).trans (labels D g) := rfl

/-- 係数変更で各成分の像は一致する。 -/
theorem labels_map {i j : D.Index} (f : Label (input D) R i j) (b : R →+* S) :
    labels D (f.map b) = (labels D f).map b := rfl


end Tensor
end SHIGURE.Transport.Constraint
