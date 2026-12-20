import Formal.SHIGURE.Part5.Geometry.BettiStalk
import Formal.SHIGURE.Part2.Schemes.FreeModuleSheafSections

/-!
# 補題D.4　有限階数自由加群層の茎の座標

## Implementation notes

補題D.4 の三項の微分に同じ基底を用いるため、第2部の自由層の切断と
同じ射影を茎にも用いる。抽象的な自由基底を選ぶと切断との座標の一致が失われる。
単位層では 1 の芽によるスカラー倍を使う。有限積の保存は茎の関手の加法性から従い、
各座標の代表元に共通の近傍を選ぶ必要がない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite SHIGURE.SchemeDescent
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}} (x : X)

local notation "Oₓ" => (SheafOfModules.unit X.ringCatSheaf : X.Modules)
local notation "Oₚ" => Scheme.Modules.presheaf Oₓ

/-- 補題D.4 の階数 1 の場合に使う API。任意の点で 1 の芽を基底候補とする。 -/
private def unitVector : X.presheaf.stalk x →ₗ[X.presheaf.stalk x] (moduleStalk x).obj Oₓ :=
  LinearMap.toSpanSingleton _ _ ((Oₚ).germ ⊤ x trivial (1 : Γ(X, ⊤)))

/-- 補題D.4 の単位層の座標の API。点を含む開集合での切断が芽の代表元を与える。 -/
private theorem unitVector_germ (U : X.Opens) (h : x ∈ U) (s : Γ(X, U)) :
    unitVector x (X.presheaf.germ U x h s) = (Oₚ).germ U x h s := by
  have he : (Oₚ).germ ⊤ x trivial (1 : Γ(X, ⊤)) = (Oₚ).germ U x h (1 : Γ(X, U)) := by
    rw [← (Oₚ).germ_res_apply (homOfLE le_top) x h]
    exact congrArg ((Oₚ).germ U x h) (map_one (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom)
  letI : Module (X.presheaf.stalk x) ((Oₚ).stalk x) := ((moduleStalk x).obj Oₓ).isModule
  change X.presheaf.germ U x h s • ((Oₚ).germ ⊤ x trivial (1 : Γ(X, ⊤)) :
    (moduleStalk x).obj Oₓ) = _
  rw [he]
  exact (germ_smul x Oₓ U h s (1 : Γ(X, U))).symm.trans
    (congrArg ((Oₚ).germ U x h) (mul_one s))

/-- 補題D.4 の単位層の API。芽の等号を代表元の制限に戻し任意の点で全単射を得る。 -/
private theorem unitVector_bijective : Function.Bijective (unitVector x) := by
  constructor
  · intro r t
    obtain ⟨U, h, s, rfl⟩ := X.presheaf.germ_exist x r
    obtain ⟨V, k, a, rfl⟩ := X.presheaf.germ_exist x t
    rw [unitVector_germ, unitVector_germ]
    intro he
    obtain ⟨W, hw, i, j, eq⟩ := (Oₚ).germ_eq x h k s a he
    change X.presheaf.map i.op s = X.presheaf.map j.op a at eq
    rw [← X.presheaf.germ_res_apply i x hw, ← X.presheaf.germ_res_apply j x hw, eq]
  · intro t
    obtain ⟨U, h, s, rfl⟩ := (Oₚ).germ_exist x t
    exact ⟨X.presheaf.germ U x h s, unitVector_germ x U h s⟩

/-- 補題D.4 の自由層の API。有限性は本文の有限階数から、有限積の保存は
`moduleStalk_additive` から得る。 -/
private def productStalk {J : Type u} [Finite J] (F : J → X.Modules) :
    (moduleStalk x).obj (∏ᶜ F) ≃ₗ[X.presheaf.stalk x] (∀ j, (moduleStalk x).obj (F j)) :=
  ((isLimitOfHasProductOfPreservesLimit (moduleStalk x) F).conePointUniqueUpToIso
    (ModuleCat.productConeIsLimit fun j => (moduleStalk x).obj (F j))).toLinearEquiv

/-- 補題D.4 の有限積の API。各座標は同じ有限族の射影の茎で計算する。 -/
private theorem productStalk_apply {J : Type u} [Finite J] (F : J → X.Modules)
    (m : (moduleStalk x).obj (∏ᶜ F)) (j : J) :
    productStalk x F m j = (moduleStalk x).map (Pi.π F j) m :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (IsLimit.conePointUniqueUpToIso_hom_comp
      (isLimitOfHasProductOfPreservesLimit (moduleStalk x) F)
      (ModuleCat.productConeIsLimit fun j => (moduleStalk x).obj (F j)) ⟨j⟩)) m

/-- 補題D.4 の各項の有限階数自由表示に使う局所環上の座標。任意の点と
本文の有限階数を入力とし、階数 0 も含む。 -/
def freeStalkEquiv (n : ℕ) :
    (moduleStalk x).obj (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules) ≃ₗ[X.presheaf.stalk x]
      (Fin n → X.presheaf.stalk x) :=
  ((moduleStalk x).mapIso (freeSheafProductIso X n)).toLinearEquiv.trans <|
    (productStalk x (fun _ : ULift.{u} (Fin n) => Oₓ)).trans <|
      (LinearEquiv.piCongrRight fun _ =>
        (LinearEquiv.ofBijective (unitVector x) (unitVector_bijective x)).symm).trans
          (LinearEquiv.funCongrLeft _ _ Equiv.ulift.symm)

/-- 補題D.4 の微分行列を切断から計算するための `freeStalkEquiv` の API。
点を含む任意の開集合の切断について第2部の有限自由座標と芽が可換となる。 -/
theorem freeStalkEquiv_germ (n : ℕ) (U : X.Opens) (h : x ∈ U)
    (s : Γ((SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules), U)) (i : Fin n) :
    freeStalkEquiv x n ((Scheme.Modules.presheaf
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules)).germ U x h s) i =
      X.presheaf.germ U x h (freeModuleSheafSectionsEquiv X U n s i) := by
  let F : ULift.{u} (Fin n) → X.Modules := fun _ => Oₓ
  let e := LinearEquiv.ofBijective (unitVector x) (unitVector_bijective x)
  let M : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n))
  change e.symm (productStalk x F ((moduleStalk x).map (freeSheafProductIso X n).hom
    (M.presheaf.germ U x h s)) ⟨i⟩) = _
  rw [LinearEquiv.symm_apply_eq, productStalk_apply, moduleStalk_map_germ, moduleStalk_map_germ]
  exact (unitVector_germ x U h (freeModuleSheafSectionsEquiv X U n s i)).symm

end SHIGURE.Diagnostic.Betti
