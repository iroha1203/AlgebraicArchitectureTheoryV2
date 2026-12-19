import Formal.SHIGURE.Part5.Transport.ConstraintClosure

/-!
# 構成14.10c　全代数での検査と指定された可換式

## Implementation notes

許容部分で第8章と同じ比較を定める式を取ったとき、全代数での検査は
どの生記録の上でも元の比較に条件を追加しない。必要な仮定は各環内での
許容性の比較不変性と方程式の意味だけで、係数間での関手性は使用しない。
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

variable (D : Input k) (E : Equations D) [Algebra k R]

/-- 生の可換式の解が全テストに通ることの確認。係数変更で新しく許容される場合も含む。 -/
theorem tested_of_matches
    (invariance : ∀ (A : Type u) [CommRing A] [Algebra k A], Invariant D E A)
    (meaning : ∀ {A : Type u} [CommRing A] [Algebra k A] {x y : Raw D A}
      (p : valid D x) (q : valid D y) (f : Label D A x.index y.index),
      matchesAll D E x y f →
        ∃ a : normal D A ⟨x,p⟩ ⟶ normal D A ⟨y,q⟩, normalLabel D a = f)
    {x y : Raw D R} {f : Label D R x.index y.index} (h : matchesAll D E x y f) :
    tested D E x y f := by
  refine ⟨fun _ => h,?_⟩
  intro A _ _ ρ
  have e := matchesAll_map D E ρ h
  exact ⟨invariance A e,fun p q => meaning p q _ e⟩

/-- 元の比較に課した方程式は生記録の全テストからも回復される。 -/
theorem matches_of_tested
    (equations : ∀ {x y : Record D R} (g : x ⟶ y),
      matchesAll D E ((normal D R).symm x).val ((normal D R).symm y).val (normalLabel D g))
    {x y : Raw D R} {f : Label D R x.index y.index} (h : tested D E x y f) :
    matchesAll D E x y f := by
  by_cases p : valid D x
  · obtain ⟨g,eq⟩ := (tested_iff D E p ((tested_invariant D E h).mp p) f).mp h
    rw [← eq]
    exact equations g
  · exact h.1 p

end SHIGURE.Transport.Constraint
