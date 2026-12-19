import Formal.SHIGURE.Part5.Geometry.EtaleLocalRing

/-!
# 補題D.1　余極限から幾何点の体への評価

## Implementation notes

近傍ごとの評価を余極限の普遍性で貼り合わせる。代表の選択から環準同型を作る方法では加法と乗法のために共通細分を取り直す必要がある。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

open CommRingCat
variable [IsSepClosed Ω]

/-- 補題D.1 の近傍の細分が大域関数の芽を保つ。 -/
theorem sectionGerm_res {U V : B.Etale} (f : U ⟶ V) (y : (lifts x).obj U) (s : functions V) :
    sectionGerm x y (res f s) = sectionGerm x ((lifts x).map f y) s :=
  DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    ((point x).toPresheafFiber_w f y (rings B))) (ULift.up s)

/-- 補題D.1 の近傍上での評価は大域関数の余極限上の準同型に降りる。 -/
def toField : strictRing x →+* Ω :=
  ULift.ringEquiv.toRingHom.comp ((point x).presheafFiberDesc
    (P := rings B) (T := .of (ULift.{u+1} Ω))
    (fun U y => ofHom (ULift.ringEquiv.symm.toRingHom.comp
      ((evaluate x (U := U) y).comp ULift.ringEquiv.toRingHom))) (by
        intro U V f y
        ext s
        exact DFunLike.congr_fun (evaluate_res x f y) s.down)).hom

/-- 補題D.1 の余極限上の準同型は各近傍に戻すと元の評価に一致する。 -/
theorem toField_sectionGerm {U : B.Etale} (y : (lifts x).obj U) (s : functions U) :
    toField x (sectionGerm x y s) = evaluate x y s := by
  unfold toField sectionGerm
  simp only [RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, (point x).toPresheafFiber_presheafFiberDesc (hφ := _) _ U y]
  rfl

end SHIGURE.SmallEtale
