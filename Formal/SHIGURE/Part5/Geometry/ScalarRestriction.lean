import Formal.SHIGURE.Part5.Geometry.ScalarComparePaths
import Formal.SHIGURE.Part5.Geometry.ScalarOverlapComp

/-!
# 付録D.2　重なりを制限したときのチャート間の比較

## Implementation notes

三重の重なりから二重の重なりへの射を任意の試験スキームの射 `f` として扱う。
二重の重なりでの比較をそのまま三重の比較と同一視すると、二段の逆像と
一段の逆像の違いが残る。両端で逆像の合成同型を挿入し、共通の読み出しに
向かう二つの射の合成則を `map_comparison` で合わせる。添字の取り出しは
試験スキームの制限と分け、三つのチャートのうちどの二つを選ぶ場合にも同じ補題を使う。
-/

open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.SmallEtale
universe u v w
namespace SHIGURE.Diagnostic.Scalar

open RootFamily
attribute [local instance] hasSheafifyModule

variable {T T' : Scheme.{u}} {L S : Type u} {I : Type v} [Finite S]
  {R : I → CommRingCat.{u}} (f : T' ⟶ T) (g : ∀ i, T ⟶ Spec (R i))
  (a : ∀ i, L → S → R i) (c : L → S → Γ(T, ⊤))
  (e : ∀ i l s, overlapMap (g i) (a i l s) = c l s) (Λ : Type u) [Ring Λ]

/-- 付録D.2 の三重の重なりから二つのチャートを選ぶための `compareSystems` の補題。
読み出しの一致 `e` を同じ添字で制限する。 -/
theorem compareSystems_reindex {J : Type w} (σ : J → I) (l : L) (i j : J) :
    compareSystems (R := fun k => R (σ k)) (fun k => g (σ k)) (fun k => a (σ k))
      c (fun k => e (σ k)) Λ l i j = compareSystems g a c e Λ l (σ i) (σ j) := rfl

/-- 付録D.2 の根の層の二重の重なりでの比較をさらに引き戻す。
重なり上の読み出しの一致 `e` から `overlapSystem_comp` で両端の合成則を得る。 -/
theorem compareSystems_restrict (l : L) (V : (Set S)ᵒᵖ) (i j : I) :
    (backward f Λ).map ((compareSystems g a c e Λ l i j).hom.app V) ≫
      (backwardComp f (g j) Λ).hom.app
        ((system (𝟙 (Spec (R j))) (product (linear (a j))) (product_dvd (linear (a j)))
          Λ l).obj V) =
    (backwardComp f (g i) Λ).hom.app
        ((system (𝟙 (Spec (R i))) (product (linear (a i))) (product_dvd (linear (a i)))
          Λ l).obj V) ≫
      (compareSystems (fun k => f ≫ g k) a (fun l s => f.appTop (c l s))
        (fun k => overlapMap_comp_apply f (g k) (a k) c (e k)) Λ l i j).hom.app V :=
  map_comparison (backward f Λ)
    ((overlapSystem (g i) (a i) c (e i) Λ l).app V)
    ((overlapSystem (g j) (a j) c (e j) Λ l).app V)
    ((overlapSystem (f ≫ g i) (a i) _ (overlapMap_comp_apply f (g i) (a i) c (e i)) Λ l).app V)
    ((overlapSystem (f ≫ g j) (a j) _ (overlapMap_comp_apply f (g j) (a j) c (e j)) Λ l).app V)
    _ _ _ (overlapSystem_comp f (g i) (a i) c (e i) Λ l V)
    (overlapSystem_comp f (g j) (a j) c (e j) Λ l V)

variable [Finite L] {K : Cells.{u}}

/-- 付録D.2 の三重の重なりで `compareComplexes` を二つのチャートに制限する。
構成16.8 の支持と面単調性は添字の選び方によらない。 -/
theorem compareComplexes_reindex {J : Type w} (σ : J → I) (U : Support K S)
    (h : U.FaceMono) (i j : J) :
    compareComplexes (R := fun k => R (σ k)) (fun k => g (σ k)) (fun k => a (σ k))
      c (fun k => e (σ k)) Λ U h i j = compareComplexes g a c e Λ U h (σ i) (σ j) := rfl

/-- 付録D.2 の診断複体の二重の重なりでの比較をさらに引き戻す。
構成16.8 の有限性と面単調性の下で、定理16.9 の合成則 `overlapComplex_comp`
を両チャートに適用する。 -/
theorem compareComplexes_restrict (U : Support K S) (h : U.FaceMono) (i j : I) :
    ((backward f Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (compareComplexes g a c e Λ U h i j).hom ≫
      (CellSheaf.compIso (backward (g j) Λ) (backward f Λ) (backward (f ≫ g j) Λ)
        (backwardComp f (g j) Λ) (scalarComplex (𝟙 (Spec (R j))) (a j) Λ U h)).hom =
    (CellSheaf.compIso (backward (g i) Λ) (backward f Λ) (backward (f ≫ g i) Λ)
        (backwardComp f (g i) Λ) (scalarComplex (𝟙 (Spec (R i))) (a i) Λ U h)).hom ≫
      (compareComplexes (fun k => f ≫ g k) a (fun l s => f.appTop (c l s))
        (fun k => overlapMap_comp_apply f (g k) (a k) c (e k)) Λ U h i j).hom :=
  map_comparison ((backward f Λ).mapHomologicalComplex (ComplexShape.up ℤ))
    (overlapComplex (g i) (a i) c (e i) Λ U h)
    (overlapComplex (g j) (a j) c (e j) Λ U h)
    (overlapComplex (f ≫ g i) (a i) _ (overlapMap_comp_apply f (g i) (a i) c (e i)) Λ U h)
    (overlapComplex (f ≫ g j) (a j) _ (overlapMap_comp_apply f (g j) (a j) c (e j)) Λ U h)
    _ _ _ (overlapComplex_comp f (g i) (a i) c (e i) Λ U h)
    (overlapComplex_comp f (g j) (a j) c (e j) Λ U h)

end SHIGURE.Diagnostic.Scalar
