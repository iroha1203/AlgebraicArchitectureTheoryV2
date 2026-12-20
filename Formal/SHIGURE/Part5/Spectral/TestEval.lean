import Formal.SHIGURE.Part5.Spectral.TestAbove

/-!
# 定理D.8・16.32　試験対象上の切断と小 étale site の順像

## Implementation notes

層条件を示す前に、各試験対象への制限を前層の段階で順像と比較する。
幾何点での値だけでは近傍上の切断を貼り合わせる写像が得られないため、
`aboveIso` が誘導する同相に沿って局所定数関数を輸送する。
構成D.7 の多項式の基底変更則を `hp` とし、試験対象の étale 制限に対する
閉性を `stable` とする。商の滑らかな試験では後者を `smooth_restrict` が与える。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory) (Λ : Type u) [Ring Λ]

/-- 定理D.8 の `aboveIso` の逆射は étale 近傍の細分と可換。
多項式の基底変更則と試験対象の閉性により、両射影を用いて比較できる。 -/
theorem aboveIso_inv_naturality {U V : Y.obj.base.Etale} (d : U ⟶ V) :
    (aboveIso p hp stable Y U).inv ≫ (roots p hp).map (along stable Y d) =
      ((Scheme.Etale.forget _).map ((change (display p Y)).map d)).left ≫
        (aboveIso p hp stable Y V).inv := by
  apply (roots_isPullback p hp (arrow stable Y V)).hom_ext
  · rw [Category.assoc, ← Functor.map_comp, along_arrow, aboveIso_inv_snd, Category.assoc,
      aboveIso_inv_snd, Over.w]
  · rw [Category.assoc, (roots_isPullback p hp (along stable Y d)).w, ← Category.assoc,
      aboveIso_inv_fst, along_base, Category.assoc, aboveIso_inv_fst]
    exact (change_map_isPullback (display p Y) d).w

/-- 定理D.8・16.32 の降下に使う前層の比較同型。構成D.7 の基底変更則と
試験対象の閉性の下で、補題D.6 の任意の係数環に対し順像の切断を復元する。 -/
def evalIso :
    (localSite stable Y).op ⋙ sections p hp Λ ≅ (direct (display p Y) Λ).val := by
  refine NatIso.ofComponents (fun U =>
    (LocallyConstant.congrLeftₗ (Z := ULift.{u+1} Λ) Λ
      (aboveIso p hp stable Y U.unop).schemeIsoToHomeo).toModuleIso) ?_
  intro U V f
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant ((roots p hp).obj (restrict stable Y U.unop)) (ULift.{u+1} Λ) := s
  exact congrArg (fun k : above (display p Y) V.unop ⟶
    (roots p hp).obj (restrict stable Y U.unop) => t (k z))
    (aboveIso_inv_naturality p hp stable Y f.unop)

/-- 定理D.8 の `evalIso` の順方向。構成D.7 の基底変更則で得た逆射に沿って
補題D.6 の係数の切断を引き戻す。 -/
theorem evalIso_hom_app (U : Y.obj.base.Etale) :
    (evalIso p hp stable Y Λ).hom.app (op U) =
      ModuleCat.ofHom (LocallyConstant.comapₗ Λ
        ⟨(aboveIso p hp stable Y U).inv, (aboveIso p hp stable Y U).inv.continuous⟩) := rfl

/-- 定理D.8 の `evalIso` の逆方向。構成D.7 の基底変更則で得た順射に沿って
補題D.6 の係数の切断を引き戻す。 -/
theorem evalIso_inv_app (U : Y.obj.base.Etale) :
    (evalIso p hp stable Y Λ).inv.app (op U) =
      ModuleCat.ofHom (LocallyConstant.comapₗ Λ
        ⟨(aboveIso p hp stable Y U).hom, (aboveIso p hp stable Y U).hom.continuous⟩) := rfl

end SHIGURE.Diagnostic.Tests
