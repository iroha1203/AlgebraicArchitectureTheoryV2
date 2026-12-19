import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# 構成14.10b　テンソル方式の印と辺の輸送

## Implementation notes

加群圏の係数拡張関手における純テンソルの計算を用いる。
mathlib の左加群の規約に合わせ、本文の x ⊗ 1 を 1 ⊗ x と表す。
-/

open CategoryTheory
open scoped TensorProduct ChangeOfRings
universe u v
noncomputable section
namespace SHIGURE.Transport.Execution.Marked.Change.Tensor
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (b : R →+* S)

/-- 各頂点で指定元を取る。 -/
abbrev points (R : Type u) [CommRing R] := forget (ModuleCat.{u} R)

/-- 環射の定める指定元の係数変更。 -/
def mark : points R ⟶ ModuleCat.extendScalars b ⋙ points S where
  app _ x := (1 : S) ⊗ₜ[R,b] x
  naturality _ _ f := funext fun x => (ModuleCat.ExtendScalars.map_tmul b f 1 x).symm

/-- 恒等係数変更の比較で元の印が戻る。 -/
theorem mark_id (M : ModuleCat.{u} R) (x : M) :
    (ModuleCat.extendScalarsId R).hom.app M ((mark (RingHom.id R)).app M x) = x :=
  ModuleCat.extendScalarsId_hom_app_one_tmul M x

/-- 二段の係数変更の標準比較で印が一致する。 -/
theorem mark_comp (c : S →+* T) (M : ModuleCat.{u} R) (x : M) :
    (ModuleCat.extendScalarsComp b c).hom.app M ((mark (c.comp b)).app M x) =
      (mark c).app _ ((mark b).app M x) :=
  ModuleCat.extendScalarsComp_hom_app_one_tmul b c M x

end SHIGURE.Transport.Execution.Marked.Change.Tensor
