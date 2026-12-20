import Formal.SHIGURE.Part5.Geometry.ScalarChartPath

/-!
# 付録D.2　大域の診断複体から重なりへの二つの経路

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

variable [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 付録D.2 の大域からの制限における診断複体の逆像の合成同型。 -/
def viaChartComplex :=
  (CellSheaf.compIso (backward i Λ) (backward g Λ) (backward p Λ)
    (viaChart i g p hp Λ).symm (scalarComplex B.toSpecΓ a Λ U h)).symm

/-- 付録D.2 の大域の複体からチャートを経由して重なりに制限する射。 -/
def viaComplex :=
  (viaChartComplex i g a p hp Λ U h).hom ≫
    ((backward g Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (chartComplex i a b ha Λ U h).hom

/-- 付録D.2 の基底射 p に沿う大域の診断複体の比較。
係数射は制限と等しいので構成16.8 の多項式の比較を作れる。 -/
def globalComplex (d : Γ(B, ⊤) →+* Γ(T, ⊤)) (hd : d = p.appTop.hom) :=
  changeComplexIso (t := B.toSpecΓ) (t' := T.toSpecΓ) _ _ (product_dvd (linear a))
    (product_dvd (linear fun l s => p.appTop (a l s))) d p
    (by rw [hd]; exact (Scheme.toSpecΓ_naturality p).symm)
    (linear_map _ (by intro l s; rw [hd])) (product_monic (linear_monic a)) Λ U h


/-- 付録D.2 の係数射の等式を、構造層の制限に沿う比較の等式に移す。 -/
theorem globalComplex_eq (d : Γ(B, ⊤) →+* Γ(T, ⊤)) (hd : d = p.appTop.hom) :
    globalComplex a p Λ U h p.appTop.hom rfl = globalComplex a p Λ U h d hd := by
  subst d
  rfl

/-- 付録D.2 の大域から重なりへの制限に補題D.1 の合成則を適用する。 -/
theorem chartComplex_comp :
    ((backward g Λ).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (chartComplex i a b ha Λ U h).hom ≫
      (overlapComplex g b (fun l s => (g ≫ i).appTop (a l s))
        (overlapMap_via i g a b ha (g ≫ i) rfl) Λ U h).hom =
      (CellSheaf.compIso (backward i Λ) (backward g Λ) (backward (g ≫ i) Λ)
        (backwardComp g i Λ) (scalarComplex B.toSpecΓ a Λ U h)).hom ≫
        (globalComplex a (g ≫ i) Λ U h (g ≫ i).appTop.hom rfl).hom := by
  let d := (overlapMap g).comp (toChartMap i)
  have he : d = (g ≫ i).appTop.hom := overlapMap_toChartMap i g
  have hw : T.toSpecΓ ≫ Spec.map (ofHom d) = (g ≫ i) ≫ B.toSpecΓ := by
    rw [he]
    exact (Scheme.toSpecΓ_naturality (g ≫ i)).symm
  have hd : ∀ l s, d (a l s) = (g ≫ i).appTop (a l s) := by rw [he]; exact fun _ _ => rfl
  rw [globalComplex_eq a (g ≫ i) Λ U h d he]
  exact changeComplexIso_comp (t := B.toSpecΓ) (t' := 𝟙 (Spec R)) (t'' := T.toSpecΓ)
    _ _ _ (product_dvd (linear a)) (product_dvd (linear b))
    (product_dvd (linear fun l s => (g ≫ i).appTop (a l s)))
    (toChartMap i) i (toChartMap_spec i) (linear_map _ (toChartMap_apply i a b ha))
    (overlapMap g) g (overlapMap_spec g)
    (linear_map _ (overlapMap_via i g a b ha (g ≫ i) rfl))
    hw (linear_map d hd)
    (product_monic (linear_monic a)) (product_monic (linear_monic b)) Λ U h

/-- 付録D.2 の複体での二段の制限。標準合成同型で移した後に各支持での
比較射が大域から直接引き戻す射と一致する。 -/
theorem viaComplex_overlap :
    viaComplex i g a b ha p hp Λ U h ≫
      (overlapComplex g b (fun l s => p.appTop (a l s))
        (overlapMap_via i g a b ha p hp) Λ U h).hom =
      (globalComplex a p Λ U h p.appTop.hom rfl).hom := by
  subst p
  have hv : viaChart i g (g ≫ i) rfl Λ = (backwardComp g i Λ).symm := by
    simp [viaChart]
  rw [viaComplex, viaChartComplex, hv, Iso.symm_hom, Category.assoc,
    chartComplex_comp]
  exact Iso.inv_hom_id_assoc _ _

end SHIGURE.Diagnostic.Scalar
