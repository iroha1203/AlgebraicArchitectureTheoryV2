import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Gluing

/-!
# 付録D.2　共通の正則読み出しの貼り合わせ

## Implementation notes

構成16.8 の読み出しを一つずつアフィン直線への射に移すと、開被覆の重なりを
スキームの引き戻しのまま扱える。重なり自体のアフィン性は不要で、幾何点での
値だけを比較すると失われる冪零元の情報も保つ。添字ごとに貼り合わせるため、
読み出しと Source の有限性はここでは使わない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace

namespace SHIGURE.Diagnostic.Scalar

universe u v
variable {B : Scheme.{u}} {L S : Type*}

/-- 付録D.2 の貼り合わせを一つの正則関数に適用する補題。
仮定は開被覆と重なり上の二つの制限の一致である。 -/
private theorem exists_glue_section (𝒰 : Scheme.OpenCover.{v} B)
    (f : ∀ i, Γ(𝒰.X i, ⊤))
    (agree : ∀ i j, (pullback.fst (𝒰.f i) (𝒰.f j)).appTop (f i) =
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop (f j)) :
    ∃ a : Γ(B, ⊤), ∀ i, (𝒰.f i).appTop a = f i := by
  let g (i : 𝒰.I₀) := (toSpecMvPolyIntEquiv Unit (X := 𝒰.X i)).symm (fun _ => f i)
  have compat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    intro i j
    apply (toSpecMvPolyIntEquiv Unit).injective
    funext x
    rw [toSpecMvPolyIntEquiv_comp, toSpecMvPolyIntEquiv_comp]
    simp only [g, Equiv.apply_symm_apply, agree]
  refine ⟨toSpecMvPolyIntEquiv Unit (𝒰.glueMorphisms g compat) (), fun i => ?_⟩
  rw [← toSpecMvPolyIntEquiv_comp, 𝒰.ι_glueMorphisms]
  exact congrFun (Equiv.apply_symm_apply _ (fun _ : Unit => f i)) ()

/-- 付録D.2 の読み出しの貼り合わせ。構成16.8 の各式と各 Source について
チャート間で正則関数が一致するという仮定から大域的な族を一意に得る。 -/
theorem existsUnique_glue_readings (𝒰 : Scheme.OpenCover.{v} B)
    (f : ∀ i, L → S → Γ(𝒰.X i, ⊤))
    (agree : ∀ i j l s, (pullback.fst (𝒰.f i) (𝒰.f j)).appTop (f i l s) =
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop (f j l s)) :
    ∃! a : L → S → Γ(B, ⊤), ∀ i l s, (𝒰.f i).appTop (a l s) = f i l s := by
  choose a ha using fun l s => exists_glue_section 𝒰 (fun i => f i l s)
    (fun i j => agree i j l s)
  refine ⟨a, fun i l s => ha l s i, ?_⟩
  intro b hb
  funext l s
  exact Scheme.OpenCover.ext_elem (U := ⊤) (b l s) (a l s) 𝒰
    (fun i => (hb i l s).trans (ha l s i).symm)

/-- 付録D.2 のアフィンチャート版。構成16.8 の読み出しを各座標環の元で与え、
重なりでの一致を構造層の切断として比較する。 -/
theorem existsUnique_glue_affine_readings (𝒰 : Scheme.AffineOpenCover.{v} B)
    (f : ∀ i, L → S → 𝒰.X i)
    (agree : ∀ i j l s,
      (pullback.fst (𝒰.f i) (𝒰.f j)).appTop ((Scheme.ΓSpecIso (𝒰.X i)).inv (f i l s)) =
      (pullback.snd (𝒰.f i) (𝒰.f j)).appTop ((Scheme.ΓSpecIso (𝒰.X j)).inv (f j l s))) :
    ∃! a : L → S → Γ(B, ⊤), ∀ i l s,
      (𝒰.f i).appTop (a l s) = (Scheme.ΓSpecIso (𝒰.X i)).inv (f i l s) :=
  existsUnique_glue_readings 𝒰.openCover
    (fun i l s => (Scheme.ΓSpecIso (𝒰.X i)).inv (f i l s)) agree

/-- 付録D.2 のチャートへの基底変更。貼り合わせで得た制限の等式から、
大域切断環のスペクトラムへの射を表し、かつ構成16.8 の読み出しを各座標環に
戻す係数写像を得る。チャート射に必要な性質は制限の等式だけである。 -/
theorem exists_affine_chart_map {R : CommRingCat.{u}} (i : Spec R ⟶ B)
    (a : L → S → Γ(B, ⊤)) (f : L → S → R)
    (h : ∀ l s, i.appTop (a l s) = (Scheme.ΓSpecIso R).inv (f l s)) :
    ∃ b : Γ(B, ⊤) →+* R, Spec.map (CommRingCat.ofHom b) = i ≫ B.toSpecΓ ∧
      ∀ l s, b (a l s) = f l s := by
  refine ⟨(i.appTop ≫ (Scheme.ΓSpecIso R).hom).hom, ?_, ?_⟩
  · change Spec.map (i.appTop ≫ (Scheme.ΓSpecIso R).hom) = _
    rw [Spec.map_comp, SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality]
  · intro l s
    change (Scheme.ΓSpecIso R).hom (i.appTop (a l s)) = _
    rw [h, Iso.inv_hom_id_apply]

end SHIGURE.Diagnostic.Scalar
