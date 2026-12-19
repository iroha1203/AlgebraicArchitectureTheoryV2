import Formal.SHIGURE.Part5.Transport.ProtocolPolynomialBounds
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFixedSharedModulePullbackCoherence

/-!
# 構成14.10b　相対テスト上の印の合成

## Implementation notes

印の切断を引き戻す部分と構造射の三角形で読み替える部分を分ける。
後者には命題7.9 の加群層と同じ比較を使い、任意のテストでの構造射の等式を
保持する。アフィン座標を選ぶとこの一般のテストでの合成を直接扱えない。
-/

open AlgebraicGeometry CategoryTheory
open SHIGURE.PolynomialRealizations SHIGURE.SchemeDescent SHIGURE.RealizationFamilies
universe u
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Poly
variable {X Y Z T S R : Scheme.{u}}

/-- 印を単位加群からの射と見て、構造射の比較を施す前の切断を取る。 -/
private def sectionPull (f : Y ⟶ X) {M : X.Modules} (x : unitModule X ⟶ M) :
    unitModule Y ⟶ (Scheme.Modules.pullback f).obj M :=
  (unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x

/-- 二段の切断の逆像を、第2部の単位加群の合成比較で同定する。 -/
private theorem sectionPull_comp (f : Y ⟶ X) (k : Z ⟶ Y) {M : X.Modules}
    (x : unitModule X ⟶ M) :
    sectionPull k (sectionPull f x) ≫ (Scheme.Modules.pullbackComp k f).hom.app M =
      sectionPull (k ≫ f) x := by
  have hu : (unitModulePullbackIso k).inv ≫
      (Scheme.Modules.pullback k).map (unitModulePullbackIso f).inv ≫
      (Scheme.Modules.pullbackComp k f).hom.app (unitModule X) =
        (unitModulePullbackIso (k ≫ f)).inv := by
    apply (cancel_mono (unitModulePullbackIso (k ≫ f)).hom).mp
    simp only [Category.assoc]
    rw [← unitModulePullbackIso_comp f k]
    simp only [Iso.map_inv_hom_id_assoc, Iso.inv_hom_id]
  have hn := (Scheme.Modules.pullbackComp k f).hom.naturality x
  simp only [Functor.comp_map] at hn
  simp only [sectionPull, Functor.map_comp, Category.assoc, hn]
  simpa only [Category.assoc] using congrArg
    (fun h => h ≫ (Scheme.Modules.pullback (k ≫ f)).map x) hu

variable {q : T ⟶ X} {p : S ⟶ X} {r : R ⟶ X}

/-- 三角形の比較を加える前に、切断の逆像から構造射の比較を分ける。 -/
private theorem pull_formula (a : S ⟶ T) (E : X.Modules) (x : ModulePoint E q) :
    modulePointPullback q a E x = sectionPull a x ≫ (Scheme.Modules.pullbackComp a q).hom.app E :=
  (Category.assoc (unitModulePullbackIso a).inv ((Scheme.Modules.pullback a).map x)
    ((Scheme.Modules.pullbackComp a q).hom.app E)).symm

/-- 相対テストでの引き戻しを切断の逆像と三角形の比較に分解する。 -/
private theorem point_formula (t : Over.mk p ⟶ Over.mk q) (E : X.Modules) (x : ModulePoint E q) :
    modulePointPullbackOver t E x =
      sectionPull t.left x ≫ (Scheme.Modules.pullbackComp t.left q).hom.app E ≫
        (Scheme.Modules.pullbackCongr (Over.w t)).hom.app E := by
  obtain ⟨a,ha,rfl⟩ := Over.homMk_surjective t
  change S ⟶ T at a
  change a ≫ q = p at ha
  subst p
  exact (congrArg (fun h => h ≫ 𝟙 _) (pull_formula a E x)).trans (Category.assoc _ _ _)

/-- 構成14.10b の印の合成で、二つの相対テストの三角形を貼り合わせる。 -/
theorem point_comp (t : Over.mk p ⟶ Over.mk q) (l : Over.mk r ⟶ Over.mk p)
    (E : X.Modules) (x : ModulePoint E q) :
    modulePointPullbackOver l E (modulePointPullbackOver t E x) =
      modulePointPullbackOver (l ≫ t) E x := by
  have paste := FixedShared.moduleTrianglePasting E q t.left l.left p r
    (Over.w t) (Over.w l) (Over.w (l ≫ t))
  have hs := sectionPull_comp t.left l.left x
  rw [point_formula, point_formula, point_formula]
  erw [← hs]
  simp only [sectionPull, Category.assoc, Functor.map_comp] at paste ⊢
  rw [paste]
  rfl

/-- 構造射の等式だけでテストを変えた印は、同じ等式で引き戻しを読み替えた切断。 -/
theorem point_congr {q' : T ⟶ X} (w : q = q') (E : X.Modules) (x : ModulePoint E q) :
    modulePointPullbackOver
      (Over.homMk (𝟙 T) ((Category.id_comp q).trans w) : Over.mk q' ⟶ Over.mk q) E x =
      x ≫ (Scheme.Modules.pullbackCongr w).hom.app E := by
  subst q'
  rw [point_formula, sectionPull, Category.assoc]
  change (unitModulePullbackIso (𝟙 T)).inv ≫ (Scheme.Modules.pullback (𝟙 T)).map x ≫
      (Scheme.Modules.pullbackComp (𝟙 T) q).hom.app E ≫
      (Scheme.Modules.pullbackCongr (Category.id_comp q)).hom.app E = x ≫ 𝟙 _
  rw [FixedShared.modulePullback_atId_hom, (Scheme.Modules.pullbackId T).hom.naturality,
    ← unitModulePullbackIso_id, Iso.inv_hom_id_assoc]
  exact (Category.comp_id x).symm

/-- テスト射を底の射に沿って送り、命題7.9 の操作と同じ比較で印を読み替える。 -/
theorem point_map (f : Y ⟶ X) {g : S ⟶ Y} {h : R ⟶ Y}
    (l : Over.mk h ⟶ Over.mk g) (E : X.Modules)
    (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    modulePointPullbackOver l ((Scheme.Modules.pullback f).obj E) x ≫
        (Scheme.Modules.pullbackComp h f).hom.app E =
      modulePointPullbackOver (g' := h ≫ f) (g := g ≫ f) ((Over.map f).map l) E
        (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) := by
  obtain ⟨a, ha, rfl⟩ := Over.homMk_surjective l
  change R ⟶ S at a
  change a ≫ g = h at ha
  subst h
  have e : modulePointPullbackOver
      (Over.homMk a rfl : Over.mk (a ≫ g) ⟶ Over.mk g)
      ((Scheme.Modules.pullback f).obj E) x =
      modulePointPullback g a ((Scheme.Modules.pullback f).obj E) x :=
    Category.comp_id _
  rw [e]
  exact (modulePointPullback_comp f g a E x).symm

end SHIGURE.Transport.Execution.Marked.Poly
