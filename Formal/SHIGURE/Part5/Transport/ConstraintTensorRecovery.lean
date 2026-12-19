import Formal.SHIGURE.Part5.Transport.ConstraintTensorMatches

/-!
# 構成14.10c　テンソル部分の比較の復元

## Implementation notes

追加制約を課した第8章の正規形の間の射を、条件を忘れた後の比較から全行列を保って復元する。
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

/-- 正規形の間で比較の存在条件が一致する。 -/
theorem normal_matches (f : Label (input D) R x.1 y.1) :
    Matches (terms D (chosen D)) (Intertwining.underlying x) (Intertwining.underlying y) f ↔
    Matches (chosen D) (Intertwining.underlying (Tensor.underlying D x))
      (Intertwining.underlying (Tensor.underlying D y)) (labels D f) :=
  Tensor.matches_iff D (chosen D) (Intertwining.underlying (Tensor.underlying D x))
    (Intertwining.underlying (Tensor.underlying D y)) f

/-- 元の記録へ戻したとき、同じ行列の比較が存在する。 -/
theorem forget_exists (g : x ⟶ y) :
    ∃ a : Tensor.underlying D x ⟶ Tensor.underlying D y,
      normalLabel D a = labels D (normalLabel (input D) g) :=
  recover (x := Tensor.underlying D x) (y := Tensor.underlying D y)
    ((normal_matches D (x := x) (y := y) _).mp (matches_normal (terms D (chosen D)) g))

/-- 元の許容記録の比較は追加制約を課した記録の比較に持ち上がる。 -/
theorem lift_exists (g : Tensor.underlying D x ⟶ Tensor.underlying D y) :
    ∃ a : x ⟶ y, normalLabel (input D) a = (labels D).symm (normalLabel D g) := by
  apply recover (x := x) (y := y) (t := terms D (chosen D))
  apply (normal_matches D (x := x) (y := y) _).mpr
  rw [Equiv.apply_symm_apply]
  exact matches_normal (chosen D) g


end Tensor
end SHIGURE.Transport.Constraint
