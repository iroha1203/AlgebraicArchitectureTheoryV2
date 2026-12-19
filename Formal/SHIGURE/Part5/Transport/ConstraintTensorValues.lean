import Formal.SHIGURE.Part5.Transport.ConstraintTensorSelectSquare
import Formal.SHIGURE.Part5.Transport.CompatibilityValueSquare

/-!
# 構成14.10c　宣言制限とテンソル記録上の観測

## Implementation notes

小文脈での多重線形な記録に対してだけ不変性を仮定する。許される比較の正確な範囲を保ち、有限個の原始読み取り、出力、値条件を運ぶ。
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
open Restriction
variable {D : Input k} (C : Plan D)
variable {n m : ℕ}

/-- 原始式は検査を外した後も同じ座標で評価される。 -/
theorem read_underlying (q : Inputs (input D) n) (x : Record (input D) R) :
    read D q (underlying D x) = read (input D) q x := by
  funext j
  exact congrArg (fun f => MvPolynomial.aeval f (q x.1 j))
    (forget_coordinates (P := D.spec x.1) x.2.data)

/-- 原始式を保持座標へ引き戻すと宣言制限と可換になる。 -/
theorem read_pull (q : Inputs (input (smaller C)) n) (x : Record (input D) R) :
    read (input D) (Compatibility.pullInputs (D := D) C q) x =
      read (input (smaller C)) q ((Tensor.select C R).obj x) :=
  (read_underlying (D := D) _ x).symm.trans
    ((Compatibility.read_pull C q (underlying D x)).trans
      (read_underlying (D := smaller C) q ((Tensor.select C R).obj x)))

/-- 小文脈のテンソル記録上で比較不変な観測を元のテンソル記録上へ引き戻す。 -/
def pullObservation (o : Observation (input (smaller C)) n m) : Observation (input D) n m where
  coordinates := Compatibility.pullInputs (D := D) C o.coordinates
  output := o.output
  fixed {A} _ _ {x y} f j := by
    rw [read_pull, read_pull]
    exact o.fixed ((Tensor.select C A).map f) j

/-- 各入力の読み取りは係数の像を取る。 -/
theorem read_select_map (q : Inputs (input (smaller C)) n)
    (b : R →ₐ[k] S) (x : Record (input D) R) :
    read (input (smaller C)) q ((Tensor.select C S).obj ((send (input D) b).obj x)) =
      values b.toRingHom (read (input D) (Compatibility.pullInputs (D := D) C q) x) :=
  (Tensor.read_pull C q _).symm.trans (funext (read_map (input D) b _ x))

/-- 設定14.9(3)(4) の最終演算と値条件の可換性。 -/
theorem output_select_region (v : Observation (input (smaller C)) n m) (V : Region k m)
    (b : R →ₐ[k] S) (x : Record (input D) R)
    (hx : evaluate (pullObservation C v).output
      (read (input D) (pullObservation C v).coordinates x) ∈ V.locus R) :
    evaluate v.output (read (input (smaller C)) v.coordinates
      ((Tensor.select C S).obj ((send (input D) b).obj x))) =
      (Compatibility.regionMap V b ⟨_,hx⟩).val := by
  rw [read_select_map, evaluate_map]
  rfl


end Tensor
end SHIGURE.Transport.Constraint
