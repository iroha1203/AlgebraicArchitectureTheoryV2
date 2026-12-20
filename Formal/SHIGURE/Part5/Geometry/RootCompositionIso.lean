import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootTransitionComp
import Formal.SHIGURE.Part5.Geometry.EtaleCompareComp
import Formal.SHIGURE.Part5.Geometry.CellComposition

/-!
# 付録D.2・定理16.9　根の層と診断複体の基底変更同型の合成則

## Implementation notes

根の層の比較射は引き戻し正方形の上辺に依存する。二段の遷移射の合成と
合成後の係数表示から作った遷移射は `transition_comp` で一致するため、
上辺の等式で `compare_comp` を移す。これにより、合成後の多項式を二段の
係数変更の式に固定せず、重なり上で与えられた表示のまま比較できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.SmallEtale
universe u
namespace SHIGURE.Diagnostic.RootFamily

attribute [local instance] hasSheafifyModule

variable {B B' B'' : Scheme.{u}}

/-- 付録D.2 で使う `compare_comp` の上辺を等式に沿って移す補題。
三つの正方形は根スキームの `transition_isPullback` から得る。 -/
private theorem compare_comp_of_eq (Λ : Type u) [Ring Λ]
    {Z Z' Z'' : Scheme.{u}} {i : Z' ⟶ Z} {j : Z'' ⟶ Z'} {k : Z'' ⟶ Z}
    {p : Z ⟶ B} {q : Z' ⟶ B'} {r : Z'' ⟶ B''} {g : B' ⟶ B} {f : B'' ⟶ B'}
    (a : IsPullback i q p g) (b : IsPullback j r q f) (c : IsPullback k r p (f ≫ g))
    (e : j ≫ i = k) :
    (backward f Λ).map (compare a Λ) ≫ compare b Λ =
      (backwardComp f g Λ).hom.app (direct p Λ) ≫ compare c Λ := by
  subst k
  exact compare_comp Λ a b c

variable {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A'']
  {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')} {t'' : B'' ⟶ Spec (.of A'')}
  {S L : Type u}
  (P : L → Set S → A[X]) (P' : L → Set S → A'[X]) (P'' : L → Set S → A''[X])
  (d : ∀ l, ∀ {V W : Set S}, V ⊆ W → P l V ∣ P l W)
  (d' : ∀ l, ∀ {V W : Set S}, V ⊆ W → P' l V ∣ P' l W)
  (d'' : ∀ l, ∀ {V W : Set S}, V ⊆ W → P'' l V ∣ P'' l W)
  (b : A →+* A') (g : B' ⟶ B) (w : t' ≫ Spec.map (ofHom b) = g ≫ t)
  (m : ∀ l V, (P l V).map b = P' l V)
  (c : A' →+* A'') (f : B'' ⟶ B') (w' : t'' ≫ Spec.map (ofHom c) = f ≫ t')
  (m' : ∀ l V, (P' l V).map c = P'' l V)
  (w'' : t'' ≫ Spec.map (ofHom (c.comp b)) = (f ≫ g) ≫ t)
  (m'' : ∀ l V, (P l V).map (c.comp b) = P'' l V)
  (hp : ∀ l V, (P l V).Monic) (hp' : ∀ l V, (P' l V).Monic) (Λ : Type u) [Ring Λ]

/-- 付録D.2 の根の層の合成則。係数表示と基底の両立を `w`, `w'`、同じ読み出しに
由来する多項式の一致を `m`, `m'` で表す。`w''`, `m''` は合成の関手性から、
中間のモニック性 `hp'` は `hp` と `m` から得られる。 -/
theorem changeSystemIso_comp (l : L) (V : (Set S)ᵒᵖ) :
    (backward f Λ).map ((changeSystemIso P P' d d' b g w m hp Λ l).hom.app V) ≫
      (changeSystemIso P' P'' d' d'' c f w' m' hp' Λ l).hom.app V =
        (backwardComp f g Λ).hom.app ((system t P d Λ l).obj V) ≫
          (changeSystemIso P P'' d d'' (c.comp b) (f ≫ g) w'' m'' hp Λ l).hom.app V :=
  compare_comp_of_eq Λ (transition_isPullback b g w (m l V.unop))
    (transition_isPullback c f w' (m' l V.unop))
    (transition_isPullback (c.comp b) (f ≫ g) w'' (m'' l V.unop))
    (transition_comp b g w (m l V.unop) c f w' (m' l V.unop))

/-- 付録D.2 の診断複体における定理16.9 の基底変更同型の合成則。
構成16.8 の有限性と面単調性を使い、`changeSystemIso_comp` の等式を
小 étale 層の複体の射に移す。 -/
theorem changeComplexIso_comp [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    ((backward f Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (changeComplexIso P P' d d' b g w m hp Λ U h).hom ≫
        (changeComplexIso P' P'' d' d'' c f w' m' hp' Λ U h).hom =
      (CellSheaf.compIso (backward g Λ) (backward f Λ) (backward (f ≫ g) Λ)
        (backwardComp f g Λ) (complex t P d Λ U h)).hom ≫
        (changeComplexIso P P'' d d'' (c.comp b) (f ≫ g) w'' m'' hp Λ U h).hom :=
  CellSheaf.complexIso_comp (system t P d Λ) (system t' P' d' Λ) (system t'' P'' d'' Λ)
    (backward g Λ) (backward f Λ) (backward (f ≫ g) Λ) (backwardComp f g Λ)
    (changeSystemIso P P' d d' b g w m hp Λ)
    (changeSystemIso P' P'' d' d'' c f w' m' hp' Λ)
    (changeSystemIso P P'' d d'' (c.comp b) (f ≫ g) w'' m'' hp Λ)
    (changeSystemIso_comp P P' P'' d d' d'' b g w m c f w' m' w'' m'' hp hp' Λ) U h

end SHIGURE.Diagnostic.RootFamily
