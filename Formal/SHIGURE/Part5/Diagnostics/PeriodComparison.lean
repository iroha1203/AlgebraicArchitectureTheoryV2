import Formal.SHIGURE.Part5.Diagnostics.PeriodPerfect
import Formal.SHIGURE.Part5.Diagnostics.PeriodAdjoint
import Formal.SHIGURE.Part5.Diagnostics.LawSum
import Formal.SHIGURE.Part5.Diagnostics.CellComparison

/-!
# 系16.16a　診断比較と双対評価

## Implementation notes

有限 Source、Law 添字とセル系による複体の有限生成性から完全性を得る。同じ入力で命題16.2 の比較の随伴式と同型の自然性を確認する。
-/

open CategoryTheory HomologicalComplex
universe u v w y z r t
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (R : Input D N V)
  (Λ : Type r) [Field Λ] (m : CellMap K M) (n : CellMap M N)
  (ρ : T → U) (σ : U → V) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

open Period

/-- 系16.16a の診断複体に対する定理16.15 の適用。各次数の有限性は定義16.1 から得る。 -/
theorem period_perfect (i : ℤ) : (pairing (P.complex Λ) i).IsPerfPair := by
  letI := P.finite_X Λ i
  exact perfect _ _

/-- 系16.16a の生成比較の随伴式。命題16.2 の粗視化と辺・面・支持整合を使用する。 -/
theorem period_adjoint (i : ℤ) (x : Q.H Λ i) (y : (dualChain (P.complex Λ)).homology i) :
    let F := comparison P Q Λ m ρ hq hm hs
    pairing (P.complex Λ) i (homologyMap F i x) y =
      pairing (Q.complex Λ) i x (homologyMap (dualChainMap F) i y) :=
  adjoint _ _ _ _

/-- 系16.16a で定理16.15 の双対同型と生成比較が可換であること。 -/
theorem period_natural (i : ℤ) :
    let F := comparison P Q Λ m ρ hq hm hs
    (homologyMap F i).hom.dualMap.comp (dualHomologyEquiv (P.complex Λ) i).toLinearMap =
      (dualHomologyEquiv (Q.complex Λ) i).toLinearMap.comp
        (homologyMap (dualChainMap F) i).hom := by
  intro F
  exact LinearMap.ext fun y => LinearMap.ext fun x =>
    period_adjoint P Q Λ m ρ hq hm hs i x y

end SHIGURE.Diagnostic.Input
