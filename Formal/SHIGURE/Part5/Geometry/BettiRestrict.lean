import Formal.SHIGURE.Part5.Geometry.BettiStalk

/-!
# 補題D.4　開近傍への制限と加群の茎

## Implementation notes

補題D.4 の近傍上の自由複体と元の複体を同じ局所環の上で比較するため、
開埋め込みの茎写像に沿ってスカラーを制限する。mathlib の
`Scheme.Modules.restrictStalkNatIso` はアーベル群に値を取るため、
剰余体とのテンソル積に使う線形性を共通の近傍で確認する。
自然性はこの既存の同型から引き継ぎ、複体の微分にも適用できるようにする。
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X)

/-- 補題D.4 の開近傍での構造層の芽の比較。開埋め込みの切断同型を使う。 -/
private theorem stalkMap_germ_image (U : X.Opens) (h : x ∈ U) (a : Γ(Y, f ''ᵁ U)) :
    f.stalkMap x (Y.presheaf.germ (f ''ᵁ U) (f x) ⟨x, h, rfl⟩ a) =
      X.presheaf.germ U x h ((f.appIso U).hom a) := by
  rw [f.germ_stalkMap_apply, f.appIso_hom, ConcreteCategory.comp_apply,
    X.presheaf.germ_res_apply]

/-- 補題D.4 の開近傍での加群の芽の比較。制限は像の上の切断を使う。 -/
private theorem restrict_germ (M : Y.Modules) (U : X.Opens) (h : x ∈ U)
    (m : Γ(M.restrict f, U)) :
    (restrictStalkNatIso f x).hom.app M ((M.restrict f).presheaf.germ U x h m) =
      M.presheaf.germ (f ''ᵁ U) (f x) ⟨x, h, rfl⟩ m :=
  ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app f x M h) m

/-- 補題D.4 の制限に伴う茎同型の線形性。開埋め込みの切断同型が作用を移す。 -/
private theorem restrict_smul (M : Y.Modules) (r : Y.presheaf.stalk (f x))
    (m : atStalk x (M.restrict f)) :
    (restrictStalkNatIso f x).hom.app M (f.stalkMap x r • m) =
      r • (show atStalk (f x) M from (restrictStalkNatIso f x).hom.app M m) := by
  obtain ⟨U, hu, a, rfl⟩ := Y.presheaf.germ_exist (f x) r
  obtain ⟨V, hv, b, rfl⟩ := (M.restrict f).presheaf.germ_exist x m
  let W := f ⁻¹ᵁ U ⊓ V
  have hw : x ∈ W := ⟨hu, hv⟩
  have hi : f ''ᵁ W ≤ U := (f.image_mono inf_le_left).trans (f.image_preimage_le U)
  rw [← Y.presheaf.germ_res_apply (homOfLE hi) (f x) ⟨x, hw, rfl⟩,
    ← (M.restrict f).presheaf.germ_res_apply (homOfLE inf_le_right) x hw,
    stalkMap_germ_image f x W hw]
  erw [← germ_smul x (M.restrict f), restrict_germ, restrict_germ, ← germ_smul (f x) M]
  let c := Y.presheaf.map (homOfLE hi).op a
  let d := (M.restrict f).presheaf.map (homOfLE (show W ≤ V from inf_le_right)).op b
  change M.presheaf.germ (f ''ᵁ W) (f x) _ ((f.appIso W).inv ((f.appIso W).hom c) •
    (show Γ(M, f ''ᵁ W) from d)) = _
  rw [Iso.hom_inv_id_apply]

/-- 補題D.4 の局所計算で使う茎の比較。開近傍とその点だけを仮定し、
局所環上の加群の自然同型を得る。 -/
def restrictStalkIso :
    Scheme.Modules.restrictFunctor f ⋙ moduleStalk x ⋙
      ModuleCat.restrictScalars (f.stalkMap x).hom ≅ moduleStalk (f x) := by
  let g (M : Y.Modules) :
      (ModuleCat.restrictScalars (f.stalkMap x).hom).obj (atStalk x (M.restrict f)) ⟶
        atStalk (f x) M := ModuleCat.ofHom
    (X := ↑((ModuleCat.restrictScalars (f.stalkMap x).hom).obj (atStalk x (M.restrict f)))) {
    __ := ((restrictStalkNatIso f x).hom.app M).hom
    map_smul' := by
      intro r m
      exact restrict_smul f x M r m }
  haveI (M : Y.Modules) : IsIso (g M) := by
    haveI : IsIso ((forget₂ _ Ab.{u}).map (g M)) :=
      inferInstanceAs (IsIso ((restrictStalkNatIso f x).hom.app M))
    exact isIso_of_reflects_iso _ (forget₂ _ Ab.{u})
  refine NatIso.ofComponents (fun M ↦ asIso (g M)) ?_
  intro M N φ
  apply (forget₂ _ Ab.{u}).map_injective
  exact (restrictStalkNatIso f x).hom.naturality φ

/-- 補題D.4 の `restrictStalkIso` を開近傍上の切断から計算する公式。 -/
theorem restrictStalkIso_hom_app_germ (M : Y.Modules) (U : X.Opens) (h : x ∈ U)
    (m : Γ(M.restrict f, U)) :
    (restrictStalkIso f x).hom.app M ((M.restrict f).presheaf.germ U x h m) =
      M.presheaf.germ (f ''ᵁ U) (f x) ⟨x, h, rfl⟩ m :=
  restrict_germ f x M U h m

end SHIGURE.Diagnostic.Betti
