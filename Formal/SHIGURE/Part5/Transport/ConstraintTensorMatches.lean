import Formal.SHIGURE.Part5.Transport.ConstraintTensorPrimitive
import Formal.SHIGURE.Part5.Transport.ConstraintTensorPins

/-!
# 構成14.10c　原始保存式と比較の対応

## Implementation notes

追加方程式は操作・量の項、固定名、状態行列や保持ベクトルの読み取りを変えない。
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
variable (D : Input k) (t : Terms D) (x y : Raw D R) (f : Label (input D) R x.index y.index)

/-- 係数配列をそのまま使った全代数上の原始保存式の一致。 -/
theorem forward_iff :
    Forward (terms D t) (wrap D x) (wrap D y) f ↔ Forward t x y (labels D f) := by
  constructor
  · intro h
    exact ⟨(primitive_iff D t x y f).mp h.primitive,
      fun e K _ _ p => (step_iff D x y f e K p).mp (h.square e K p),
      (source_iff D x y f).mp h.source, (target_iff D x y f).mp h.target,
      (fixed_iff D x y f).mp h.fixed,
      fun K _ _ v p => (value_iff D x y f K v p).mp (h.parameter K v p)⟩
  · intro h
    exact ⟨(primitive_iff D t x y f).mpr h.primitive,
      fun e K _ _ p => (step_iff D x y f e K p).mpr (h.square e K p),
      (source_iff D x y f).mpr h.source, (target_iff D x y f).mpr h.target,
      (fixed_iff D x y f).mpr h.fixed,
      fun K _ _ v p => (value_iff D x y f K v p).mpr (h.parameter K v p)⟩

/-- 両方向の比較条件が元の多項式記録での条件に一致する。 -/
theorem matches_iff :
    Matches (terms D t) (wrap D x) (wrap D y) f ↔ Matches t x y (labels D f) :=
  and_congr (forward_iff D t x y f) (forward_iff D t y x f.symm)


end Tensor
end SHIGURE.Transport.Constraint
