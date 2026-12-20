import Formal.SHIGURE.Part5.Geometry.ScalarCommon
import Formal.SHIGURE.Part5.Geometry.RootCompositionIso

/-!
# 付録D.2　大域切断のチャートへの制限

## Implementation notes

大域切断の環からチャートへの係数射を、アフィンの大域切断の標準同型で定める。
存在だけで済ませず、重なりへの制限と合成して構造層の制限を復元する。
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

/-- 付録D.2 の大域切断をチャートの座標環へ制限する射。 -/
abbrev toChartMap := (i.appTop ≫ (Scheme.ΓSpecIso R).hom).hom

/-- 付録D.2 のチャートの係数写像が与える可換な正方形。 -/
theorem toChartMap_spec :
    𝟙 (Spec R) ≫ Spec.map (ofHom (toChartMap i)) = i ≫ B.toSpecΓ := by
  rw [Category.id_comp]
  change Spec.map (i.appTop ≫ (Scheme.ΓSpecIso R).hom) = _
  rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]

include ha in
/-- 付録D.2 の貼り合わせの制限式から、チャート上の読み出しを回収する。 -/
theorem toChartMap_apply (l : L) (s : S) : toChartMap i (a l s) = b l s := by
  change (Scheme.ΓSpecIso R).hom (i.appTop (a l s)) = _
  rw [ha, Iso.inv_hom_id_apply]

/-- 付録D.2 の重なりへの大域切断の制限を二経路で計算する。 -/
theorem overlapMap_toChartMap :
    (overlapMap g).comp (toChartMap i) = (g ≫ i).appTop.hom := by
  ext x
  change g.appTop ((Scheme.ΓSpecIso R).inv ((Scheme.ΓSpecIso R).hom (i.appTop x))) = _
  rw [Iso.hom_inv_id_apply, Scheme.Hom.comp_appTop]
  rfl

include ha in
/-- 付録D.2 の重なりの共通の基底射に沿って得られる読み出し。
チャートの射とその上の点を合成して同じ射が得られることを使う。 -/
theorem overlapMap_via (p : T ⟶ B) (hp : g ≫ i = p) (l : L) (s : S) :
    overlapMap g (b l s) = p.appTop (a l s) := by
  rw [overlapMap_of_global g i a b ha, hp]

variable [Finite S] (Λ : Type u) [Ring Λ]

/-- 付録D.2 の大域の根の層をチャートの根の層に同定する標準比較。 -/
def chartSystem (l : L) :=
  changeSystemIso _ _ (product_dvd (linear a)) (product_dvd (linear b)) (toChartMap i) i
    (toChartMap_spec i) (linear_map _ (toChartMap_apply i a b ha))
    (product_monic (linear_monic a)) Λ l

/-- 付録D.2 の大域の診断複体をチャートの診断複体に同定する標準比較。 -/
def chartComplex [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :=
  changeComplexIso _ _ (product_dvd (linear a)) (product_dvd (linear b)) (toChartMap i) i
    (toChartMap_spec i) (linear_map _ (toChartMap_apply i a b ha))
    (product_monic (linear_monic a)) Λ U h

end SHIGURE.Diagnostic.Scalar
