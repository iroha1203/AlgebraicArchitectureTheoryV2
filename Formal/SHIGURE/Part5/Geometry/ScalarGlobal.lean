import Formal.SHIGURE.Part5.Geometry.RootComplexChange
import Formal.SHIGURE.Part5.Geometry.RootProductChange
import Formal.SHIGURE.Part5.Geometry.ScalarGlue

/-!
# 付録D.2　アフィンチャート上の根の層と診断複体の貼り合わせ

## Implementation notes

付録D.2 の一致条件は構造層の切断に対する等式なので、まず読み出しを貼り合わせる。
大域切断環上の有限根スキームを `B.toSpecΓ` に沿って引き戻すと、基底や重なりの
アフィン性が不要になる。個々の支持で別々に同型を選ぶと微分との整合を失うため、
支持の包含に関する自然同型と、それが誘導する複体の同型を同じ係数写像から作る。
チャート上では恒等射に沿う引き戻しを取り除き、補題D.1 の射影の順像とも比較する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale

noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Scalar

open RootFamily
attribute [local instance] hasSheafifyModule

/-- 構成16.8 のアフィン表示の比較。恒等射に沿う引き戻しの第一射影が同型なので、
補題D.1 の順像に移るための制限は任意の多項式と診断係数環に対して可逆である。 -/
def affineDirectIso {A : Type u} [CommRing A] (P : A[X]) (Λ : Type u) [Ring Λ] :
    direct (display (𝟙 (Spec (.of A))) P) Λ ≅ direct (projection P) Λ := by
  let j := toModel (𝟙 (Spec (.of A))) P
  haveI : IsIso j := (square (𝟙 (Spec (.of A))) P).isIso_fst_of_isIso
  have hj : j ≫ projection P = display (𝟙 _) P :=
    (square (𝟙 _) P).w.trans (Category.comp_id _)
  exact {
    hom := restriction _ _ Λ (inv j) ((IsIso.inv_comp_eq _).mpr hj.symm)
    inv := restriction _ _ Λ j hj
    hom_inv_id := by simp only [restriction_comp, IsIso.hom_inv_id, restriction_id]
    inv_hom_id := by simp only [restriction_comp, IsIso.inv_hom_id, restriction_id] }

/-- 付録D.2 の `affineDirectIso` の逆射は、アフィン表示への第一射影に沿う制限。
引き戻し正方形から補題D.1 の射影との可換性を得る。 -/
theorem affineDirectIso_inv {A : Type u} [CommRing A] (P : A[X]) (Λ : Type u) [Ring Λ] :
    (affineDirectIso P Λ).inv = restriction _ _ Λ (toModel (𝟙 (Spec (.of A))) P)
      ((square (𝟙 _) P).w.trans (Category.comp_id _)) := rfl

/-- 付録D.2 のアフィン表示の比較と構成16.8 の部分族の制限は可換。
支持の包含から得られる多項式の整除だけを使う。 -/
theorem affineDirectIso_inv_restriction {A : Type u} [CommRing A] {P Q : A[X]}
    (r : Q ∣ P) (Λ : Type u) [Ring Λ] :
    (affineDirectIso P Λ).inv ≫ restriction _ _ Λ (embed (𝟙 (Spec (.of A))) r)
        (embed_display _ _) =
      restriction _ _ Λ (inclusion r) (inclusion_projection r) ≫ (affineDirectIso Q Λ).inv := by
  simp only [affineDirectIso_inv, restriction_comp, embed_model]

variable {B : Scheme.{u}} {L S : Type u} [Finite L] [Finite S]

/-- 付録D.2 の大域貼り合わせ。アフィン開被覆と重なりでの正則読み出しの一致は
付録D.2、有限な読み出し添字・Source と面に沿う支持の包含は構成16.8 による。
一意な大域読み出しから作った根の層と診断複体の各チャートへの逆像を、
同じチャートの有限根スキームの順像、支持の制限、診断複体とそれぞれ同定する。 -/
theorem existsUnique_glue_affine_diagnostics (𝒰 : Scheme.AffineOpenCover.{v} B)
    (f : ∀ i, L → S → 𝒰.X i)
    (agree : ∀ i j l s,
      (pullback.fst (𝒰.f i) (𝒰.f j)).appTop ((Scheme.ΓSpecIso (𝒰.X i)).inv (f i l s)) =
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop ((Scheme.ΓSpecIso (𝒰.X j)).inv (f j l s)))
    (Λ : Type u) [Ring Λ] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono) :
    ∃! a : L → S → Γ(B, ⊤),
      (∀ i l s, (𝒰.f i).appTop (a l s) = (Scheme.ΓSpecIso (𝒰.X i)).inv (f i l s)) ∧
      ∀ i,
        let T := (change (𝒰.f i)).sheafPullback (ModuleCat.{u+1} Λ)
          B.smallEtaleTopology (Spec (𝒰.X i)).smallEtaleTopology
        (∀ l V, Nonempty (T.obj (direct (display B.toSpecΓ (product (linear a) l V)) Λ) ≅
          direct (projection (product (linear (f i)) l V)) Λ)) ∧
        (∀ l, Nonempty (system B.toSpecΓ (product (linear a)) (product_dvd (linear a)) Λ l ⋙ T ≅
          system (𝟙 (Spec (𝒰.X i))) (product (linear (f i))) (product_dvd (linear (f i))) Λ l)) ∧
        Nonempty ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (scalarComplex B.toSpecΓ a Λ U h) ≅ scalarComplex (𝟙 (Spec (𝒰.X i))) (f i) Λ U h) := by
  obtain ⟨a, ha, unique⟩ := existsUnique_glue_affine_readings 𝒰 f agree
  refine ⟨a, ⟨ha, ?_⟩, fun c hc => unique c hc.1⟩
  intro i
  obtain ⟨b, hb, hf⟩ := exists_affine_chart_map (𝒰.f i) a (f i) (ha i)
  have w : 𝟙 (Spec (𝒰.X i)) ≫ Spec.map (ofHom b) = 𝒰.f i ≫ B.toSpecΓ :=
    (Category.id_comp _).trans hb
  let e := changeSystemIso _ _ (product_dvd (linear a)) (product_dvd (linear (f i)))
    b (𝒰.f i) w (linear_map b hf) (product_monic (linear_monic a)) Λ
  exact ⟨fun l V => ⟨(e l).app (op V) ≪≫ affineDirectIso _ Λ⟩, fun l => ⟨e l⟩,
    ⟨changeComplexIso _ _ (product_dvd (linear a)) (product_dvd (linear (f i)))
      b (𝒰.f i) w (linear_map b hf) (product_monic (linear_monic a)) Λ U h⟩⟩

end SHIGURE.Diagnostic.Scalar
