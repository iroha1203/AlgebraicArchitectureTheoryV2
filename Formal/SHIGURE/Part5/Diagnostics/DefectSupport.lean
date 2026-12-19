import Formal.SHIGURE.Part5.Diagnostics.DefectComparison
import Formal.SHIGURE.Part5.Diagnostics.CellComparisonSupport

/-!
# 定理16.3　粗支持部分集合の標準逆像族における欠損の合成

## Implementation notes

命題16.2 の `Input.restrict` で粗支持を制限し、中間と細側は順に逆像を取る。
細側の二重の逆像は合成による逆像と定義的に一致する。各段で独立に支持を
選ぶと同じ粗支持に由来することが保証されないので、粗側の集合だけを指定する。
一次コホモロジーの制限射は命題16.2 の可換式を `Defect.oneMap_square` に渡して扱う。
-/

universe u v w y z t
noncomputable section
namespace SHIGURE.Diagnostic.Input

open Defect

variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {T : Type w} {U : Type y} {V : Type t} {K M N : Cells.{z}}
  (P : Input D K T) (Q : Input D M U) (R : Input D N V)
  (m : CellMap K M) (n : CellMap M N) (ρ : T → U) (σ : U → V)
  (hq : Q.q = ρ ∘ P.q) (hm : m.Compatible) (hs : m.MapsSupport ρ P.support Q.support)

/-- 定理16.3 の自然性に使う全支持からの制限。命題16.2 の粗視化と条件 1–3 から
有理一次コホモロジー上で比較と制限が可換となる。 -/
theorem oneMap_restrictSupport (B : Set U) :
    (oneMap (P.restrictSupport ℚ (ρ ⁻¹' B))).comp (oneMap (P.comparison Q ℚ m ρ hq hm hs)) =
      (oneMap ((P.restrict (ρ ⁻¹' B)).comparison (Q.restrict B) ℚ m ρ hq hm
        (hs.restrict (Set.mapsTo_preimage ρ B)))).comp (oneMap (Q.restrictSupport ℚ B)) :=
  oneMap_square (P.comparison_restrictSupport Q ℚ m ρ hq hm hs B)

/-- 定理16.3 の標準逆像族の間の制限。命題16.2 の支持部分集合の包含と
粗視化、辺・面・支持整合から `Defect.six_natural` の可換正方形を得る。 -/
theorem oneMap_restrictSupportOfSubset {A B : Set U} (h : A ⊆ B) :
    (oneMap (P.restrictSupportOfSubset ℚ (Set.preimage_mono (f := ρ) h))).comp
      (oneMap ((P.restrict (ρ ⁻¹' B)).comparison (Q.restrict B) ℚ m ρ hq hm
        (hs.restrict (Set.mapsTo_preimage ρ B)))) =
    (oneMap ((P.restrict (ρ ⁻¹' A)).comparison (Q.restrict A) ℚ m ρ hq hm
      (hs.restrict (Set.mapsTo_preimage ρ A)))).comp (oneMap (Q.restrictSupportOfSubset ℚ h)) :=
  oneMap_square (P.comparison_restrictSupportOfSubset Q ℚ m ρ hq hm hs h)

variable (hr : R.q = σ ∘ Q.q) (hn : n.Compatible) (ht : n.MapsSupport σ Q.support R.support)

/-- 定理16.3 の標準逆像族に対する直接比較。命題16.2 の二つの比較から、
合成に沿う支持整合を `MapsSupport.thenMap` と `MapsSupport.restrict` で得る。 -/
theorem oneMap_thenMap_restrictSupport (A : Set V) :
    let f := oneMap ((Q.restrict (σ ⁻¹' A)).comparison (R.restrict A) ℚ n σ hr hn
      (ht.restrict (Set.mapsTo_preimage σ A)))
    let g := oneMap ((P.restrict (ρ ⁻¹' (σ ⁻¹' A))).comparison (Q.restrict (σ ⁻¹' A)) ℚ m ρ hq hm
      (hs.restrict (Set.mapsTo_preimage ρ (σ ⁻¹' A))))
    oneMap ((P.restrict ((σ ∘ ρ) ⁻¹' A)).comparison (R.restrict A) ℚ (m.thenMap n) (σ ∘ ρ)
      (coarsen_comp P Q R ρ σ hq hr) (hm.thenMap hn)
      ((hs.thenMap ht).restrict (Set.mapsTo_preimage (σ ∘ ρ) A))) = g.comp f :=
  oneMap_thenMap (P.restrict (ρ ⁻¹' (σ ⁻¹' A))) (Q.restrict (σ ⁻¹' A)) (R.restrict A)
    m n ρ σ hq hm (hs.restrict (Set.mapsTo_preimage ρ (σ ⁻¹' A))) hr hn
    (ht.restrict (Set.mapsTo_preimage σ A))

/-- 定理16.3 の標準逆像族での六項完全列と次元等式。命題16.2 の二つの比較を
制限し、有限次元性は制限後の入力にも適用できる `Input.finite_H` から得る。 -/
theorem comparison_six_restrictSupport (A : Set V) :
    let f := oneMap ((Q.restrict (σ ⁻¹' A)).comparison (R.restrict A) ℚ n σ hr hn
      (ht.restrict (Set.mapsTo_preimage σ A)))
    let g := oneMap ((P.restrict (ρ ⁻¹' (σ ⁻¹' A))).comparison (Q.restrict (σ ⁻¹' A)) ℚ m ρ hq hm
      (hs.restrict (Set.mapsTo_preimage ρ (σ ⁻¹' A))))
    Function.Injective (includeKer f g) ∧
    (includeKer f g).range = (restrictKer f g).ker ∧
    (restrictKer f g).range = (cancel f g).ker ∧
    (cancel f g).range = (push f g).ker ∧
    (push f g).range = (project f g).ker ∧
    Function.Surjective (project f g) ∧
    (defect (g.comp f)).1 + rank f g = (defect f).1 + (defect g).1 ∧
    (defect (g.comp f)).2 + rank f g = (defect f).2 + (defect g).2 :=
  comparison_six (P.restrict (ρ ⁻¹' (σ ⁻¹' A))) (Q.restrict (σ ⁻¹' A)) (R.restrict A)
    m n ρ σ hq hm (hs.restrict (Set.mapsTo_preimage ρ (σ ⁻¹' A))) hr hn
    (ht.restrict (Set.mapsTo_preimage σ A))

/-- 定理16.3 の六項列の制限自然性。命題16.2 の比較二つと粗支持の包含を使い、
中間での包含は逆像の単調性から、両段の可換性は `oneMap_restrictSupportOfSubset` から得る。 -/
theorem comparison_six_natural_restrictSupportOfSubset {A B : Set V} (h : A ⊆ B) :
    let f := fun X : Set V => oneMap ((Q.restrict (σ ⁻¹' X)).comparison (R.restrict X) ℚ n σ hr hn
      (ht.restrict (Set.mapsTo_preimage σ X)))
    let g := fun X : Set V => oneMap ((P.restrict (ρ ⁻¹' (σ ⁻¹' X))).comparison
      (Q.restrict (σ ⁻¹' X)) ℚ m ρ hq hm (hs.restrict (Set.mapsTo_preimage ρ (σ ⁻¹' X))))
    let hf := Q.oneMap_restrictSupportOfSubset R n σ hr hn ht h
    let hg := P.oneMap_restrictSupportOfSubset Q m ρ hq hm hs (Set.preimage_mono (f := σ) h)
    (mapKer (comp_square hf hg)).comp (includeKer (f B) (g B)) =
      (includeKer (f A) (g A)).comp (mapKer hf) ∧
    (mapKer hg).comp (restrictKer (f B) (g B)) =
      (restrictKer (f A) (g A)).comp (mapKer (comp_square hf hg)) ∧
    (mapCoker hf).comp (cancel (f B) (g B)) = (cancel (f A) (g A)).comp (mapKer hg) ∧
    (mapCoker (comp_square hf hg)).comp (push (f B) (g B)) =
      (push (f A) (g A)).comp (mapCoker hf) ∧
    (mapCoker hg).comp (project (f B) (g B)) =
      (project (f A) (g A)).comp (mapCoker (comp_square hf hg)) :=
  six_natural (Q.oneMap_restrictSupportOfSubset R n σ hr hn ht h)
    (P.oneMap_restrictSupportOfSubset Q m ρ hq hm hs (Set.preimage_mono (f := σ) h))

end SHIGURE.Diagnostic.Input
