import Formal.SHIGURE.Part5.Diagnostics.ConeLow
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonLabels
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# 第16章 §16.2　命題16.2 で生成した比較の写像錐

## Implementation notes

可換環上の診断複体に対して、一つの比較から複体の列と低次数の二列を得る。制限後も同じ構成を適用する。
-/

open CategoryTheory HomologicalComplex
universe u v w y z r t
noncomputable section
namespace SHIGURE.Diagnostic.Input
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (R : Input D N V)
  (Λ : Type r) [CommRing Λ] (m : CellMap K M) (n : CellMap M N)
  (ρ : T → U) (σ : U → V) (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible)
  (hs : m.MapsSupport ρ P.support Q.support)

open Cone

/-- §16.2 の三つの短完全列。命題16.2 の粗視化・辺と面の条件・支持条件から射を得る。 -/
theorem comparison_short :
    let F := comparison P Q Λ m ρ hq hm hs
    (sequence F).ShortExact ∧ (low F 0).ShortExact ∧ (low F 1).ShortExact :=
  ⟨short _, low_zero_one _⟩

/-- §16.2 の短完全列を命題16.2 の共通ラベル部分集合への制限に適用する。 -/
theorem labels_short (B : Set (Label D.value)) :
    let F := comparisonLabels P Q Λ m ρ hq hm hs B
    (sequence F).ShortExact ∧ (low F 0).ShortExact ∧ (low F 1).ShortExact :=
  ⟨short _, low_zero_one _⟩

/-- §16.2 の短完全列を命題16.2 の粗支持の標準逆像による制限に適用する。 -/
theorem support_short (B : Set U) :
    let F := (P.restrict (ρ ⁻¹' B)).comparison (Q.restrict B) Λ m ρ hq hm
      (hs.restrict (Set.mapsTo_preimage ρ B))
    (sequence F).ShortExact ∧ (low F 0).ShortExact ∧ (low F 1).ShortExact :=
  comparison_short _ _ _ _ _ _ _ _

end SHIGURE.Diagnostic.Input
