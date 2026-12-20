import Formal.SHIGURE.Part5.Geometry.EtaleAboveComp
import Formal.SHIGURE.Part5.Geometry.EtaleAdjunctionComp

/-!
# 付録D.2　小 étale 層の基底変更の合成と直像の比較

## Implementation notes

逆像は二段と一段で別々の左随伴を選ぶ。近傍の引き戻しの標準同型を順像に適用し、
そこから左随伴の合成同型を得る。補題D.1 の比較をこの同型とともに順像側で照合し、
近傍上の局所定数関数の前合成の一致に帰着する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
attribute [local instance] hasSheafifyModule

variable {B B' B'' : Scheme.{u}} (f : B'' ⟶ B') (g : B' ⟶ B) (Λ : Type u) [Ring Λ]

/-- 付録D.2 の任意の基底変更の順像関手。 -/
abbrev forward := (change g).sheafPushforwardContinuous (ModuleCat.{u+1} Λ)
  B.smallEtaleTopology B'.smallEtaleTopology

/-- 付録D.2 の小 étale site における逆像関手。 -/
abbrev backward := (change g).sheafPullback (ModuleCat.{u+1} Λ)
  B.smallEtaleTopology B'.smallEtaleTopology

/-- 付録D.2 の逆像と順像の随伴。 -/
abbrev inverseAdj : backward g Λ ⊣ forward g Λ :=
  (change g).sheafAdjunctionContinuous _ _ _

/-- 付録D.2 の二段の順像を近傍の合成同型で移す。 -/
def forwardComp : forward f Λ ⋙ forward g Λ ≅ forward (f ≫ g) Λ :=
  Functor.sheafPushforwardContinuousComp' (changeComp f g).symm _ _ _ _

/-- 付録D.2 の逆像の標準合成同型。 -/
def backwardComp : backward g Λ ⋙ backward f Λ ≅ backward (f ≫ g) Λ :=
  leftComp (inverseAdj g Λ) (inverseAdj f Λ) (inverseAdj (f ≫ g) Λ) (forwardComp f g Λ)

variable {Z Z' Z'' : Scheme.{u}} {i : Z' ⟶ Z} {j : Z'' ⟶ Z'}
  {q : Z' ⟶ B'} {p : Z ⟶ B} {r : Z'' ⟶ B''} {g : B' ⟶ B} {f : B'' ⟶ B'}
  (h : IsPullback i q p g) (k : IsPullback j r q f)
  (c : IsPullback (j ≫ i) r p (f ≫ g))

/-- 付録D.2 の二段の比較の随伴像は一段での比較の随伴像になる。
合成の正方形には二つの引き戻しの貼り合わせを使える。 -/
theorem compareAdj_comp :
    compareAdj h Λ ≫ (forward g Λ).map (compareAdj k Λ) ≫
      (forwardComp f g Λ).hom.app (direct r Λ) = compareAdj c Λ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => LocallyConstant.ext fun z => ?_
  let t : LocallyConstant (above p U.unop) (ULift.{u+1} Λ) := s
  exact congrArg (fun a => t a)
    (congrArg (fun a : above r ((change (f ≫ g)).obj U.unop) ⟶ above p U.unop => a z)
      (compareAbove_comp h k c U.unop))

/-- 付録D.2 の合成則。補題D.1 の比較を二段引き戻す射と合成射による比較を
標準同型の下で同一視する。 -/
theorem compare_comp :
    (backward f Λ).map (compare h Λ) ≫ compare k Λ =
      (backwardComp f g Λ).hom.app (direct p Λ) ≫ compare c Λ := by
  apply leftComp_eq (inverseAdj g Λ) (inverseAdj f Λ) (inverseAdj (f ≫ g) Λ)
    (forwardComp f g Λ) (compare h Λ) (compare k Λ) (compare c Λ)
  rw [inverseAdj, inverseAdj, inverseAdj, homEquiv_compare, homEquiv_compare, homEquiv_compare]
  exact compareAdj_comp Λ h k c

end SHIGURE.SmallEtale
