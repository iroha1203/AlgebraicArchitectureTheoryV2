import Formal.SHIGURE.Part5.Geometry.ScalarComplexPath
import Formal.SHIGURE.Part5.Geometry.ScalarRestriction

/-!
# 付録D.2　貼り合わせた診断の制限とチャート間の遷移同型

## Implementation notes

アフィン開被覆のチャートを任意の添字で取り出し、同じスキームから各チャートへの射を
比較する。二つの射を取れば二重の重なり、三つ取れば三重の重なりを含む。
制限の比較には構造層の大域切断から各チャートへの実際の射を使い、
チャートの層に対する同型の存在だけで済ませない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Opposite
open SHIGURE.SmallEtale
noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Scalar
open RootFamily
attribute [local instance] hasSheafifyModule

variable {B T : Scheme.{u}} {I : Type v} {R : I → CommRingCat.{u}} {S L : Type u}
  (j : ∀ i, Spec (R i) ⟶ B) (g : ∀ i, T ⟶ Spec (R i))
  (a : L → S → Γ(B, ⊤)) (b : ∀ i, L → S → R i)
  (ha : ∀ i l s, (j i).appTop (a l s) = (Scheme.ΓSpecIso (R i)).inv (b i l s))
  (p : T ⟶ B) (hp : ∀ i, g i ≫ j i = p)

include ha hp in

/-- 付録D.2 の大域切断の制限に対応する重なりの等式。
貼り合わせの存在と制限式は `existsUnique_glue_affine_diagnostics` から得られる。 -/
theorem compatible (i : I) (l : L) (s : S) :
    overlapMap (g i) (b i l s) = p.appTop (a l s) :=
  overlapMap_via (j i) (g i) a (b i) (ha i) p (hp i) l s

variable [Finite S] (Λ : Type u) [Ring Λ]

/-- 付録D.2 の大域の根の層をチャート i に制限し、その上で重なりへ移した後、
指定された遷移同型を施すと、チャート k を経由した制限と一致する。 -/
theorem viaSystem_compare (l : L) (V : (Set S)ᵒᵖ) (i k : I) :
    viaSystem (j i) (g i) a (b i) (ha i) p (hp i) Λ l V ≫
      (compareSystems g b (fun l s => p.appTop (a l s))
        (compatible j g a b ha p hp) Λ l i k).hom.app V =
    viaSystem (j k) (g k) a (b k) (ha k) p (hp k) Λ l V :=
  glue_comparison
    ((overlapSystem (g i) (b i) _ (compatible j g a b ha p hp i) Λ l).app V)
    ((overlapSystem (g k) (b k) _ (compatible j g a b ha p hp k) Λ l).app V) _ _ _
    (viaSystem_overlap (j i) (g i) a (b i) (ha i) p (hp i) Λ l V)
    (viaSystem_overlap (j k) (g k) a (b k) (ha k) p (hp k) Λ l V)

/-- 付録D.2 の診断複体の貼り合わせ。大域複体の二つのチャートを経由する制限を
結ぶ射は、各チャートの複体から作った遷移同型である。 -/
theorem viaComplex_compare [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)
    (i k : I) :
    viaComplex (j i) (g i) a (b i) (ha i) p (hp i) Λ U h ≫
      (compareComplexes g b (fun l s => p.appTop (a l s))
        (compatible j g a b ha p hp) Λ U h i k).hom =
    viaComplex (j k) (g k) a (b k) (ha k) p (hp k) Λ U h :=
  glue_comparison
    (overlapComplex (g i) (b i) _ (compatible j g a b ha p hp i) Λ U h)
    (overlapComplex (g k) (b k) _ (compatible j g a b ha p hp k) Λ U h) _ _ _
    (viaComplex_overlap (j i) (g i) a (b i) (ha i) p (hp i) Λ U h)
    (viaComplex_overlap (j k) (g k) a (b k) (ha k) p (hp k) Λ U h)

end SHIGURE.Diagnostic.Scalar
