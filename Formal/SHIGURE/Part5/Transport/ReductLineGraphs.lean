import Formal.SHIGURE.Part5.Transport.ReductLines
import Formal.SHIGURE.Part5.Transport.ReductMatches

/-!
# 構成14.10c　一つの担体を残す制限の比較

## Implementation notes

両側の比較の閉性を確認し、残る全ての許容条件を逆元の一式に帰着する。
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
namespace Lines

/-- 元の翻訳は各担体の恒等である。 -/
theorem source (A : Type) [CommRing A] : Coherent (Reduct.original plan) A :=
  coherent_single two A

/-- 保持する担体の全ての基底変換は原始構造を保つ。 -/
theorem linear {A : Type} [CommRing A] {x y : Raw (smaller plan) A}
    (f : Label (smaller plan) A x.index y.index) : Primitive (selected plan) x y f := by
  intro v
  refine ⟨fun s => (f.basis v).natural s,?_,?_⟩
  · intro K _ _
    exact ⟨(fun op => nomatch op.val), (fun q => nomatch q.val)⟩
  · intro K _ _ s z
    rfl

/-- 制限後の翻訳に対する閉性。 -/
theorem target (A : Type) [CommRing A] : Coherent (selected plan) A where
  unit _ := linear _
  product _ _ := linear _

/-- 制限後は正しい逆元だけが必要十分。 -/
theorem accepts {A : Type} [CommRing A] [Algebra ℤ A] {x : Raw (smaller plan) A} :
    valid (smaller plan) x ↔ units x :=
  ⟨units_of_valid,fun h => ⟨(fun _ l => nomatch l.val),(fun e => nomatch e.2.2),
    (fun e => nomatch e.2.2),(fun e => nomatch e.2.2),(fun r => nomatch r),
    (fun b => nomatch b),(fun n => nomatch n),h⟩⟩

/-- 同一環の任意の構造比較で逆元が正しければ、許容性は不変。
`qualified_select` と `restrictRaw` の引数 `hi` の型に合わせて比較を受け取る。
この例では `accepts` により、比較を使わずに結論が得られる。 -/
theorem stable {A : Type} [CommRing A] [Algebra ℤ A] {a b : Raw (smaller plan) A}
    {l : Label (smaller plan) A a.index b.index} (_ : Matches (selected plan) a b l)
    (ha : units a) (hb : units b) : valid (smaller plan) a ↔ valid (smaller plan) b :=
  (accepts (x := a)).trans ((iff_of_true ha hb).trans (accepts (x := b)).symm)

end Lines

end Reduct
end SHIGURE.Transport.Constraint
