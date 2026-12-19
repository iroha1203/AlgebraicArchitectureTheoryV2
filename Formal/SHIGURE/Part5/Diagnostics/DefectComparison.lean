import Formal.SHIGURE.Part5.Diagnostics.DefectInduced
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonComp

/-!
# 定理16.3　三つの reading での直接比較と相殺

## Implementation notes

命題16.2 の入力から有理比較を生成する。有限次元性も比較の合成則も入力から導く。
-/

open CategoryTheory HomologicalComplex
universe u v w y z r t
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (R : Input D N V)
  (m : CellMap K M) (n : CellMap M N)
  (ρ : T → U) (σ : U → V) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

open Defect
variable (hr : R.q = σ ∘ Q.q) (hn : n.Compatible)
  (ht : n.MapsSupport σ Q.support R.support)

/-- 定理16.3 の直接比較。命題16.2 の粗視化、辺・面整合、支持整合を二段階で使う。 -/
theorem oneMap_thenMap :
    let f := oneMap (comparison Q R ℚ n σ hr hn ht)
    let g := oneMap (comparison P Q ℚ m ρ hq hm hs)
    oneMap (comparison P R ℚ (m.thenMap n) (σ ∘ ρ) (coarsen_comp P Q R ρ σ hq hr)
      (hm.thenMap hn) (hs.thenMap ht)) = g.comp f := by
  dsimp only
  rw [comparison_thenMap, oneMap_comp]

/-- 定理16.3 の生成した二比較に対する六項完全列と二つの次元等式。 -/
theorem comparison_six :
    let f := oneMap (comparison Q R ℚ n σ hr hn ht)
    let g := oneMap (comparison P Q ℚ m ρ hq hm hs)
    Function.Injective (includeKer f g) ∧
    (includeKer f g).range = (restrictKer f g).ker ∧
    (restrictKer f g).range = (cancel f g).ker ∧
    (cancel f g).range = (push f g).ker ∧
    (push f g).range = (project f g).ker ∧
    Function.Surjective (project f g) ∧
    (defect (g.comp f)).1 + rank f g = (defect f).1 + (defect g).1 ∧
    (defect (g.comp f)).2 + rank f g = (defect f).2 + (defect g).2 := by
  letI := R.finite_H ℚ 1
  letI := Q.finite_H ℚ 1
  letI := P.finite_H ℚ 1
  exact induced_six _ _

end SHIGURE.Diagnostic.Input
