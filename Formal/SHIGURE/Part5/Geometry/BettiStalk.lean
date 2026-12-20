import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Stalk

/-!
# 補題D.4　局所環上の加群の茎

## Implementation notes

アーベル群の茎だけでは剰余体とのテンソル積が定まらない。
構造層の茎の作用を使い、近傍を共通にして線形性を証明する。
-/

open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}} (x : X) {M N : X.Modules}

/-- 補題D.4 の局所環上の加群。近傍の余極限から来る作用を使う。 -/
def atStalk (M : X.Modules) : ModuleCat.{u} (X.presheaf.stalk x) :=
  ModuleCat.of (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (X := X.toTopCat) (C := Ab) M.val.presheaf x)

/-- 補題D.4 の構造層の茎による作用を加群層の茎にも明示する。 -/
local instance stalkAction (M : X.Modules) : Module (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  (atStalk x M).isModule

/-- 補題D.4 で茎における作用は同じ開集合でのスカラー倍から得る。 -/
theorem germ_smul (M : X.Modules) (U : X.Opens) (h : x ∈ U) (a : Γ(X, U)) (m : Γ(M, U)) :
    (M.presheaf.germ U x h (a • m) : atStalk x M) =
      X.presheaf.germ U x h a • (M.presheaf.germ U x h m : atStalk x M) :=
  PresheafOfModules.germ_smul (R := X.presheaf) M.val x U h a m

/-- 補題D.4 の微分の茎。共通の近傍で作用を計算する。 -/
def atStalkMap (f : M ⟶ N) : atStalk x M ⟶ atStalk x N :=
  ModuleCat.ofHom {
    __ := ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf).hom
    map_smul' := by
      intro r m
      change ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf) (r • m) =
        r • (show N.presheaf.stalk x from ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map f.mapPresheaf) m)
      obtain ⟨U, hu, a, rfl⟩ := X.presheaf.germ_exist x r
      obtain ⟨V, hv, b, rfl⟩ := M.presheaf.germ_exist x m
      have hw : x ∈ U ⊓ V := ⟨hu, hv⟩
      rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left) x hw,
        ← M.presheaf.germ_res_apply (homOfLE inf_le_right) x hw]
      erw [← germ_smul x M, TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply, Scheme.Modules.mapPresheaf_app,
        Scheme.Modules.Hom.app_smul, germ_smul x N] }

/-- 補題D.4 の局所環上の茎を取る関手。 -/
def moduleStalk : X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) where
  obj := atStalk x
  map := atStalkMap x
  map_id M := by
    apply (forget₂ _ Ab.{u}).map_injective
    exact (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map_id M
  map_comp f g := by
    apply (forget₂ _ Ab.{u}).map_injective
    exact (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map_comp f g

/-- 補題D.4 の茎を取る関手の切断への作用。 -/
theorem moduleStalk_map_germ (f : M ⟶ N) (U : X.Opens) (h : x ∈ U) (s : Γ(M, U)) :
    ((moduleStalk x).map f) (M.presheaf.germ U x h s) =
      N.presheaf.germ U x h (f.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x h f.mapPresheaf s

/-- 補題D.4 の茎を取る関手は加法的であり、複体の微分に適用できる。 -/
instance moduleStalk_additive : (moduleStalk x).Additive where
  map_add := by
    intro M N f g
    ext m
    obtain ⟨U, h, s, rfl⟩ := M.presheaf.germ_exist x m
    change ((moduleStalk x).map (f + g)) (M.presheaf.germ U x h s) =
      ((moduleStalk x).map f) (M.presheaf.germ U x h s) +
      ((moduleStalk x).map g) (M.presheaf.germ U x h s)
    rw [moduleStalk_map_germ, moduleStalk_map_germ,
      moduleStalk_map_germ, Scheme.Modules.Hom.add_app]
    exact map_add (N.presheaf.germ U x h).hom (f.app U s) (g.app U s)

end SHIGURE.Diagnostic.Betti
