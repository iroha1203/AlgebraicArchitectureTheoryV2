import Formal.SHIGURE.Part5.Spectral.TestIdentity
import Formal.SHIGURE.Part5.Geometry.RootCompositionIso

/-!
# 定理D.8　根の層と診断複体の基底変更同型の恒等則

## Implementation notes

逆像は随伴で定めているため、恒等射による逆像と元の複体の間には
`backwardId` を次数ごとに適用する。根スキーム上での恒等則を用いて
補題D.6 の比較射をこの自然同型の成分と同定し、有限直和への射影で
複体の射を比較する。茎だけの計算では逆像の同型の選択が明示されない。

係数表示 `t` は任意に取り、補題D.6 の大域切断環では `B.toSpecΓ` を使う。
構成D.7 の特性多項式の積では `product_dvd` が整除性を、各因子の
モニック性と `product_monic` が積のモニック性を与える。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.SmallEtale
universe u v w
namespace SHIGURE.Diagnostic

namespace CellSheaf

variable {S L : Type u} [Finite L]
  {C : Type v} [Category.{w} C] [Preadditive C] [HasFiniteBiproducts C]
  (F : L → (Set S)ᵒᵖ ⥤ C) (T : C ⥤ C) [T.Additive] (j : T ≅ 𝟭 C)
  (e : ∀ l, F l ⋙ T ≅ F l)
  (he : ∀ l V, (e l).hom.app V = j.hom.app ((F l).obj V))

include he

/-- 定理D.8 の `termIso` の恒等則。構成D.7 の有限直和に逆像の加法性を使う。
各支持での恒等則 `he` は根の層では `RootFamily.changeSystemIso_id` から得る。 -/
theorem termIso_id {I : Type*} [Finite I] (a : I → Set S) :
    (termIso F F T e a).hom = j.hom.app (term F a) := by
  apply ext
  intro i l
  rw [termIso_hom_proj, he]
  exact j.hom.naturality (proj F a i l)

/-- 定理D.8 の `complexIso` の恒等則。構成D.7 の有限性と面単調性の下で、
各支持での恒等則 `he` を微分と可換な複体の射の等式に移す。 -/
theorem complexIso_id {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    (complexIso F F T e U h).hom =
      (NatTrans.mapHomologicalComplex j.hom (ComplexShape.up ℤ)).app (complex F U h) := by
  apply HomologicalComplex.hom_ext
  intro n
  match n with
  | 0 => exact termIso_id F T j e he U.v
  | 1 => exact termIso_id F T j e he U.e
  | 2 => exact termIso_id F T j e he U.f
  | .ofNat (_n + 3) => exact (isZero_zero C).eq_of_tgt _ _
  | .negSucc _n => exact (isZero_zero C).eq_of_tgt _ _

end CellSheaf

namespace RootFamily

attribute [local instance] hasSheafifyModule

variable {B : Scheme.{u}}

/-- 定理D.8 で補題D.6 の恒等比較を上辺の等式に沿って移す API。
根スキームの正方形と等式は `transition_isPullback` と `transition_id` で得る。 -/
private theorem compare_id_of_eq (Λ : Type u) [Ring Λ] {Z : Scheme.{u}}
    {p : Z ⟶ B} {i : Z ⟶ Z} (a : IsPullback i p p (𝟙 B)) (hi : i = 𝟙 Z) :
    compare a Λ = (backwardId B Λ).hom.app (direct p Λ) := by
  subst i
  exact compare_id Λ p

variable {A : Type u} [CommRing A] (t : B ⟶ Spec (.of A)) {S L : Type u}
  (P : L → Set S → A[X]) (d : ∀ l, ∀ {V W : Set S}, V ⊆ W → P l V ∣ P l W)
  (hp : ∀ l V, (P l V).Monic) (Λ : Type u) [Ring Λ]

/-- 定理D.8 の根の層における恒等則。構成D.7 の支持に関する整除性と補題D.6 の
モニック性を用いる。係数表示と多項式の一致は恒等射の関手性から従う。 -/
theorem changeSystemIso_id (l : L) (V : (Set S)ᵒᵖ) :
    (changeSystemIso (t := t) (t' := t) P P d d (RingHom.id A) (𝟙 B)
      (by rw [ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp])
      (fun _ _ ↦ Polynomial.map_id) hp Λ l).hom.app V =
        (backwardId B Λ).hom.app ((system t P d Λ l).obj V) :=
  compare_id_of_eq Λ (transition_isPullback (t := t) (t' := t) (P := P l V.unop)
    (P' := P l V.unop) (RingHom.id A) (𝟙 B)
    (by rw [ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp])
    (by rw [Polynomial.map_id])) (transition_id t (P l V.unop))

/-- 定理D.8 の診断複体の恒等則。構成D.7 の有限な添字、面単調な支持、
整除性とモニック性の下で、補題D.6 の比較から作った基底変更の射は
標準恒等同型 `backwardId` を複体に適用した射と一致する。 -/
theorem changeComplexIso_id [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    (changeComplexIso (t := t) (t' := t) P P d d (RingHom.id A) (𝟙 B)
      (by rw [ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp])
      (fun _ _ ↦ Polynomial.map_id) hp Λ U h).hom =
        (NatTrans.mapHomologicalComplex (backwardId B Λ).hom (ComplexShape.up ℤ)).app
          (complex t P d Λ U h) :=
  CellSheaf.complexIso_id (system t P d Λ) (backward (𝟙 B) Λ) (backwardId B Λ)
    (changeSystemIso (t := t) (t' := t) P P d d (RingHom.id A) (𝟙 B)
      (by rw [ofHom_id, Spec.map_id, Category.comp_id, Category.id_comp])
      (fun _ _ ↦ Polynomial.map_id) hp Λ)
    (changeSystemIso_id t P d hp Λ) U h

end RootFamily
end SHIGURE.Diagnostic
