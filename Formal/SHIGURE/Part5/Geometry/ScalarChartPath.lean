import Formal.SHIGURE.Part5.Geometry.ScalarChartMap

/-!
# 付録D.2　大域の根の層から重なりへの二つの経路

## Implementation notes

チャートの標準同型を重なりに引き戻す。二段の逆像との比較には
逆像の合成同型を明示し、基底射の等式は合成の後に使う。
これでチャートが異なっても同じ基底射からの制限を比較できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Opposite
open SHIGURE.SmallEtale
noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Scalar
open RootFamily
attribute [local instance] hasSheafifyModule
variable {B T : Scheme.{u}} {R : CommRingCat.{u}} (i : Spec R ⟶ B) (g : T ⟶ Spec R)
  {L S : Type u} (a : L → S → Γ(B, ⊤)) (b : L → S → R)
  (ha : ∀ l s, i.appTop (a l s) = (Scheme.ΓSpecIso R).inv (b l s))
  (p : T ⟶ B) (hp : g ≫ i = p) [Finite S] (Λ : Type u) [Ring Λ]

/-- 付録D.2 の共通の基底射による逆像とチャートを経由した逆像の比較。 -/
def viaChart : backward p Λ ≅ backward i Λ ⋙ backward g Λ :=
  eqToIso (congrArg (fun q => backward q Λ) hp.symm) ≪≫ (backwardComp g i Λ).symm

/-- 付録D.2 の大域の根の層のチャート同型を重なりに制限した射。
共通の基底射を二段の射に移してから制限を適用する。 -/
def viaSystem (l : L) (V : (Set S)ᵒᵖ) :=
  (viaChart i g p hp Λ).hom.app
    ((system B.toSpecΓ (product (linear a)) (product_dvd (linear a)) Λ l).obj V) ≫
      (backward g Λ).map ((chartSystem i a b ha Λ l).hom.app V)

/-- 付録D.2 の基底射 p に沿う大域の根の層の比較。
係数射は制限と等しいので構成16.8 の多項式の比較を作れる。 -/
def globalSystem (d : Γ(B, ⊤) →+* Γ(T, ⊤)) (hd : d = p.appTop.hom) (l : L) :=
  changeSystemIso (t := B.toSpecΓ) (t' := T.toSpecΓ) _ _ (product_dvd (linear a))
    (product_dvd (linear fun l s => p.appTop (a l s))) d p
    (by rw [hd]; exact (Scheme.toSpecΓ_naturality p).symm)
    (linear_map _ (by intro l s; rw [hd])) (product_monic (linear_monic a)) Λ l


/-- 付録D.2 の係数射の等式を、構造層の制限に沿う比較の等式に移す。 -/
theorem globalSystem_eq (d : Γ(B, ⊤) →+* Γ(T, ⊤)) (hd : d = p.appTop.hom) (l : L) :
    globalSystem a p Λ p.appTop.hom rfl l = globalSystem a p Λ d hd l := by
  subst d
  rfl

/-- 付録D.2 の大域から重なりへの制限に補題D.1 の合成則を適用する。 -/
theorem chartSystem_comp (l : L) (V : (Set S)ᵒᵖ) :
    (backward g Λ).map ((chartSystem i a b ha Λ l).hom.app V) ≫
      (overlapSystem g b (fun l s => (g ≫ i).appTop (a l s))
        (overlapMap_via i g a b ha (g ≫ i) rfl) Λ l).hom.app V =
      (backwardComp g i Λ).hom.app
        ((system B.toSpecΓ (product (linear a)) (product_dvd (linear a)) Λ l).obj V) ≫
        (globalSystem a (g ≫ i) Λ (g ≫ i).appTop.hom rfl l).hom.app V := by
  let d := (overlapMap g).comp (toChartMap i)
  have he : d = (g ≫ i).appTop.hom := overlapMap_toChartMap i g
  have hw : T.toSpecΓ ≫ Spec.map (ofHom d) = (g ≫ i) ≫ B.toSpecΓ := by
    rw [he]
    exact (Scheme.toSpecΓ_naturality (g ≫ i)).symm
  have hd : ∀ l s, d (a l s) = (g ≫ i).appTop (a l s) := by rw [he]; exact fun _ _ => rfl
  rw [globalSystem_eq a (g ≫ i) Λ d he]
  exact changeSystemIso_comp (t := B.toSpecΓ) (t' := 𝟙 (Spec R)) (t'' := T.toSpecΓ)
    _ _ _ (product_dvd (linear a)) (product_dvd (linear b))
    (product_dvd (linear fun l s => (g ≫ i).appTop (a l s)))
    (toChartMap i) i (toChartMap_spec i) (linear_map _ (toChartMap_apply i a b ha))
    (overlapMap g) g (overlapMap_spec g)
    (linear_map _ (overlapMap_via i g a b ha (g ≫ i) rfl))
    hw (linear_map d hd)
    (product_monic (linear_monic a)) (product_monic (linear_monic b)) Λ l V

/-- 付録D.2 の根の層での二段の制限。標準合成同型で移した後に各支持での
比較射が大域から直接引き戻す射と一致する。 -/
theorem viaSystem_overlap (l : L) (V : (Set S)ᵒᵖ) :
    viaSystem i g a b ha p hp Λ l V ≫
      (overlapSystem g b (fun l s => p.appTop (a l s))
        (overlapMap_via i g a b ha p hp) Λ l).hom.app V =
      (globalSystem a p Λ p.appTop.hom rfl l).hom.app V := by
  subst p
  have hv : viaChart i g (g ≫ i) rfl Λ = (backwardComp g i Λ).symm := by
    simp [viaChart]
  rw [viaSystem, hv, Category.assoc, chartSystem_comp]
  exact Iso.inv_hom_id_assoc ((backwardComp g i Λ).app _) _

end SHIGURE.Diagnostic.Scalar
