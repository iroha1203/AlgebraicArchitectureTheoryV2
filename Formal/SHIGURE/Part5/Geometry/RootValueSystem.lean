import Formal.SHIGURE.Part5.Geometry.RootSystem

/-!
# 定理16.9　根の層の茎と値集合の制限

## Implementation notes

定理16.9 の各直和成分を支持についての自然同型にまとめる。読み出しの添字を
座標に使うと同じ値を重複して数えるので、幾何点での相異なる根を座標に取る。
小 étale site の茎と同じ宇宙の加群を得るため、各座標の係数に `ULift` を使う。
構成16.8 で必要な整除とモニック性は `product_dvd` と `product_monic` で得られる。
-/

open CategoryTheory AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A Ω : Type u} [CommRing A] [Field Ω] {B : Scheme.{u}} (t : B ⟶ Spec (.of A))
  {S L : Type u} (P : L → Set S → A[X])
  (d : ∀ l, ∀ {V W : Set S}, V ⊆ W → P l V ∣ P l W)
  (b : A →+* Ω) (Λ : Type u) [Ring Λ]

/-- 定理16.9 の値集合上の関数加群。構成16.8 の整除 `d` が根集合の包含を与える。 -/
def valueSystem (l : L) : (Set S)ᵒᵖ ⥤ ModuleCat.{u+1} Λ where
  obj V := ModuleCat.of Λ (values (P l V.unop) b → ULift.{u+1} Λ)
  map f := ModuleCat.ofHom (LinearMap.funLeft Λ (ULift.{u+1} Λ)
    (Set.inclusion (values_mono (d l (leOfHom f.unop)) b)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 定理16.9 の `valueSystem` の各項。支持 `V` 上の多項式を係数写像 `b` で評価する。 -/
theorem valueSystem_obj (l : L) (V : Set S) :
    (valueSystem P d b Λ l).obj (op V) =
      ModuleCat.of Λ (values (P l V) b → ULift.{u+1} Λ) := rfl

/-- 定理16.9 の `valueSystem` の射。支持の包含 `e` による整除に沿って前合成する。 -/
theorem valueSystem_map (l : L) {V W : Set S} (e : V ⊆ W) :
    (valueSystem P d b Λ l).map (homOfLE e).op =
      ModuleCat.ofHom (LinearMap.funLeft Λ (ULift.{u+1} Λ)
        (Set.inclusion (values_mono (d l e) b))) := rfl

/-- 定理16.9 の `valueSystem_map` を部分族の各根で計算する。 -/
theorem valueSystem_map_apply (l : L) {V W : Set S} (e : V ⊆ W)
    (s : values (P l W) b → ULift.{u+1} Λ) (a : values (P l V) b) :
    (valueSystem P d b Λ l).map (homOfLE e).op s a =
      s (Set.inclusion (values_mono (d l e) b) a) := rfl

variable (m : ∀ l V, (P l V).Monic) [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ B)
  (hb : Spec.map (ofHom b) = x ≫ t)

/-- 定理16.9 の各根での係数を層の茎と同じ宇宙に移す。 -/
private def liftIso {M : ModuleCat.{u+1} Λ} {I : Type u} (e : M ≃ₗ[Λ] (I → Λ)) :
    M ≅ ModuleCat.of Λ (I → ULift.{u+1} Λ) :=
  (e.trans (LinearEquiv.piCongrRight fun _ => (ULift.moduleEquiv :
    ULift.{u+1} Λ ≃ₗ[Λ] Λ).symm)).toModuleIso

/-- 定理16.9 の各成分の同型。補題D.6 における茎の計算に、モニック性と
代数閉性を使う。係数写像は幾何点を与える条件 `hb` を満たすものを取る。 -/
def stalkValueIso {Q : A[X]} (hQ : Q.Monic) :
    stalk x (direct (display t Q) Λ).val ≅ ModuleCat.of Λ (values Q b → ULift.{u+1} Λ) :=
  liftIso Λ (M := stalk x (direct (display t Q) Λ).val) (rootStalk (square t Q) x hb hQ Λ)

/-- 定理16.9 の係数の宇宙変更は添字写像による制限と可換。 -/
private theorem liftIso_naturality {M N : ModuleCat.{u+1} Λ} {I J : Type u}
    (e : M ≃ₗ[Λ] (I → Λ)) (f : N ≃ₗ[Λ] (J → Λ)) (k : J → I) (r : M ⟶ N)
    (w : ∀ s, f (r s) = e s ∘ k) :
    r ≫ (liftIso Λ f).hom =
      (liftIso Λ e).hom ≫ ModuleCat.ofHom (LinearMap.funLeft Λ (ULift.{u+1} Λ) k) := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => funext fun a => ?_
  exact congrArg (fun g : J → Λ => ULift.up (g a)) (w s)

/-- 定理16.9 の茎の評価と制限の可換性。構成16.8 の整除とモニック性を
補題D.6 の引き戻し正方形に適用する。 -/
theorem rootStalk_restrict {Q R : A[X]} (hQ : Q.Monic) (hR : R.Monic) (e : R ∣ Q)
    (s : stalk x (direct (display t Q) Λ).val) :
    rootStalk (square t R) x hb hR Λ ((point x).presheafFiber.map
      (restriction (display t Q) (display t R) Λ (embed t e) (embed_display t e)).val s) =
      rootStalk (square t Q) x hb hQ Λ s ∘ Set.inclusion (values_mono e b) := by
  rw [rootStalk_apply, rootStalk_apply]
  exact rootSections_readFiber_restrict hQ (square t Q) x hb Λ
    (square t R) e (embed t e) (embed_display t e) (embed_model t e) hR s

/-- 定理16.9 の `stalkValueIso` は構成16.8 の整除に対応する制限と可換。 -/
theorem stalkValueIso_restrict {Q R : A[X]} (hQ : Q.Monic) (hR : R.Monic) (e : R ∣ Q) :
    (point x).presheafFiber.map (restriction (display t Q) (display t R) Λ (embed t e) (embed_display t e)).val ≫
        (stalkValueIso t b Λ x hb hR).hom =
      (stalkValueIso t b Λ x hb hQ).hom ≫ ModuleCat.ofHom
        (LinearMap.funLeft Λ (ULift.{u+1} Λ) (Set.inclusion (values_mono e b))) :=
  liftIso_naturality Λ (M := stalk x (direct (display t Q) Λ).val)
    (N := stalk x (direct (display t R) Λ).val)
    (I := values Q b) (J := values R b)
    (rootStalk (square t Q) x hb hQ Λ) (rootStalk (square t R) x hb hR Λ)
    (Set.inclusion (values_mono e b))
    ((point x).presheafFiber.map (restriction (display t Q) (display t R) Λ (embed t e) (embed_display t e)).val)
    (rootStalk_restrict t b Λ x hb hQ hR e)

/-- 定理16.9 の各読み出しの茎の自然同型。構成16.8 のモニック性 `m` と幾何点の
代数閉性を補題D.6 に使う。`hb` は `x ≫ t` の係数表示で、`spec_atPoint` から得られる。 -/
def stalkSystemIso (l : L) :
    system t P d Λ l ⋙ (point x).sheafFiber ≅ valueSystem P d b Λ l :=
  NatIso.ofComponents (fun V => stalkValueIso t b Λ x hb (m l V.unop))
    (fun {W V} f => stalkValueIso_restrict t b Λ x hb (m l W.unop) (m l V.unop)
      (d l (leOfHom f.unop)))

/-- 定理16.9 の `stalkSystemIso` の各成分は補題D.6 の幾何点での評価である。 -/
theorem stalkSystemIso_hom_app_apply (l : L) (V : Set S)
    (s : stalk x (direct (display t (P l V)) Λ).val) (a : values (P l V) b) :
    (stalkSystemIso t P d b Λ m x hb l).hom.app (op V) s a =
      ULift.up (rootStalk (square t (P l V)) x hb (m l V) Λ s a) := rfl

/-- 定理16.9 の `stalkSystemIso` の逆は補題D.6 により各根で指定した値から芽を得る。 -/
theorem stalkSystemIso_inv_app_apply (l : L) (V : Set S)
    (s : values (P l V) b → ULift.{u+1} Λ) :
    (stalkSystemIso t P d b Λ m x hb l).inv.app (op V) s =
      (rootStalk (square t (P l V)) x hb (m l V) Λ).symm (fun a => (s a).down) := rfl

end SHIGURE.Diagnostic.RootFamily
