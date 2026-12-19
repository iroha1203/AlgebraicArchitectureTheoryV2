import Formal.SHIGURE.Part5.Transport.ConstraintTensorRecovery
import Formal.SHIGURE.Part5.Transport.ConstraintLabelProduct

/-!
# 構成14.10c　有限自由テンソル記録から多項式記録への充満忠実な埋め込み

## Implementation notes

記録間の射を翻訳と行列で一意に復元し、単位と合成をその成分で照合する。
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
variable [Algebra k R] [Algebra k S] [Algebra k U]
open Intertwining
variable (D : Input k) {x y z : Record (input D) R}

/-- テンソル記録の比較を同じ行列による多項式記録の比較と見る。 -/
def forgetHom (g : x ⟶ y) : Tensor.underlying D x ⟶ Tensor.underlying D y :=
  (forget_exists D g).choose

/-- 埋め込みが誘導する行列の明示式。 -/
theorem forget_label (g : x ⟶ y) :
    normalLabel D (forgetHom D g) = labels D (normalLabel (input D) g) :=
  (forget_exists D g).choose_spec

/-- 全ての比較を正しく回収する。 -/
def homEquiv (x y : Record (input D) R) :
    (x ⟶ y) ≃ (Tensor.underlying D x ⟶ Tensor.underlying D y) where
  toFun := forgetHom D
  invFun g := (lift_exists D (x := x) (y := y) g).choose
  left_inv g := by
    apply normalLabel_injective (input D)
    rw [(lift_exists D (x := x) (y := y) (forgetHom D g)).choose_spec, forget_label]
    rfl
  right_inv g := by
    apply normalLabel_injective D
    rw [forget_label, (lift_exists D (x := x) (y := y) g).choose_spec]
    rfl

/-- 記録と比較の忘却関手。 -/
def inclusion (R : Type u) [CommRing R] [Algebra k R] : Record (input D) R ⥤ Record D R where
  obj := Tensor.underlying D
  map := forgetHom D
  map_id x := by
    apply normalLabel_injective D
    rw [forget_label, normalLabel_id, normalLabel_id]
    exact labels_id D _
  map_comp f g := by
    apply normalLabel_injective D
    rw [forget_label, normalLabel_comp, normalLabel_comp, forget_label, forget_label]
    exact labels_trans D _ _

/-- 多重線形条件を追加した部分は充満忠実に埋め込まれる。 -/
def fullyFaithful (R : Type u) [CommRing R] [Algebra k R] :
    (inclusion D R).FullyFaithful where
  preimage {x y} := (homEquiv D x y).symm
  map_preimage {x y} := (homEquiv D x y).apply_symm_apply
  preimage_map {x y} := (homEquiv D x y).symm_apply_apply


end Tensor
end SHIGURE.Transport.Constraint
