import Formal.SHIGURE.Part5.Geometry.RootTransition
import Formal.SHIGURE.Part5.Geometry.RootSystem

/-!
# 構成16.8・D.7　基底変更の支持に関する自然性

## Implementation notes

支持ごとの同型を選ぶだけでは微分と整合するとは限らない。
補題D.1 の標準比較を使い、整除による包含と基底変更の可換性から支持に関する
自然同型を作る。これにより全ての面への制限を一度に扱える。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A A' : Type u} [CommRing A] [CommRing A'] {B B' : Scheme.{u}}
  {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')} {S L : Type u}
  (P : L → Set S → A[X]) (P' : L → Set S → A'[X])
  (d : ∀ l, ∀ {V W : Set S}, V ⊆ W → P l V ∣ P l W)
  (d' : ∀ l, ∀ {V W : Set S}, V ⊆ W → P' l V ∣ P' l W)
  (b : A →+* A') (g : B' ⟶ B) (w : t' ≫ Spec.map (ofHom b) = g ≫ t)
  (m : ∀ l V, (P l V).map b = P' l V) (hp : ∀ l V, (P l V).Monic) (Λ : Type u) [Ring Λ]
attribute [local instance] hasSheafifyModule

/-- 定理16.9 の根の層の基底変更。支持の包含について自然な形。
係数表示の両立を `w`、多項式の一致を `m` で表す。 -/
def changeSystemIso (l : L) :
    system t P d Λ l ⋙ ((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology) ≅ system t' P' d' Λ l :=
  NatIso.ofComponents (fun V =>
    rootChange (square t _) (transition_isPullback b g w (m l V.unop)) (hp l V.unop) Λ)
    (by
      intro V W f
      exact restriction_compare (transition_isPullback b g w (m l V.unop))
        (transition_isPullback b g w (m l W.unop)) _ (embed_display t (d l (leOfHom f.unop)))
        _ (embed_display t' (d' l (leOfHom f.unop)))
        (embed_transition b g w _ _ _ _) Λ)

/-- 定理16.9 の支持ごとの同型の順方向は、逆像と順像の随伴から作った比較射。 -/
theorem changeSystemIso_hom_app (l : L) (V : Set S) :
    (changeSystemIso P P' d d' b g w m hp Λ l).hom.app (op V) =
      compare (transition_isPullback b g w (m l V)) Λ := rfl

end SHIGURE.Diagnostic.RootFamily
