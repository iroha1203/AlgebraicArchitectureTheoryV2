import Formal.SHIGURE.Part5.Geometry.EtaleRootFiber
import Formal.SHIGURE.Part5.Geometry.EtaleRestrict

/-!
# 補題D.1・D.6　幾何ファイバーの切断と相異なる根への制限

## Implementation notes

基底の射で引き戻した根スキームを扱うため、幾何ファイバーを `rootFiberIso` で
係数変更後の根代数のスペクトラムに移してから `fiberSectionsLinearEquiv` を使う。
この順序なら、異なる根が元のスキームで同じ点を与えても幾何点での値を区別できる。
係数加群の宇宙は `ULift.moduleEquiv` で元に戻す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {A Ω : Type u} [CommRing A] [Field Ω] {P Q : Polynomial A}
  {Z Y B : Scheme.{u}} {p : Z ⟶ B} {i : Z ⟶ Spec (.of (AdjoinRoot P))}
  {q : Y ⟶ B} {i' : Y ⟶ Spec (.of (AdjoinRoot Q))} {t : B ⟶ Spec (.of A)}
  (hP : P.Monic) (h : IsPullback i p (projection P) t) (x : Spec (.of Ω) ⟶ B)
  {b : A →+* Ω} (hb : Spec.map (ofHom b) = x ≫ t)
  (Λ : Type u) [Ring Λ]

section
variable [IsAlgClosed Ω]

/-- 補題D.1・D.6 の幾何ファイバーの切断を相異なる根上の関数加群に同定する。
本文のモニック性と幾何点の代数閉性は根の同定に使う。正方形 `h` と `hb` は
基底変更した根スキームと幾何点の係数写像を指定する。 -/
def rootSections :
    LocallyConstant ↥(pullback x p) (ULift.{u+1} Λ) ≃ₗ[Λ] (values P b → Λ) :=
  (LocallyConstant.congrLeftₗ Λ (rootFiberIso h x hb).schemeIsoToHomeo).trans
    ((LocallyConstant.congrRightₗ Λ ULift.moduleEquiv).trans (fiberSectionsLinearEquiv Λ hP b))

/-- 補題D.1・D.6 の `rootSections` を各根で計算する API。
モニック性と代数閉性から得る `fiberPointsEquiv` の点を幾何ファイバーへ戻す。 -/
theorem rootSections_apply (s : LocallyConstant ↥(pullback x p) (ULift.{u+1} Λ))
    (a : values P b) :
    rootSections hP h x hb Λ s a =
      (s ((rootFiberIso h x hb).inv (fiberPointsEquiv hP b a))).down := rfl

end

variable (h' : IsPullback i' q (projection Q) t) (d : Q ∣ P)
  (j : Y ⟶ Z) (e : j ≫ p = q) (hj : j ≫ i = i' ≫ inclusion d)

include hj in
/-- 補題D.1・D.6 の根スキームの閉埋込みと幾何ファイバーの表示の可換性。
`e` と `hj` は整除による射の基底変更の二つの射影条件で、モニック性は不要。 -/
theorem restrictionFiber_rootFiberIso :
    restrictionFiber p q j e x ≫ (rootFiberIso h x hb).hom =
      (rootFiberIso h' x hb).hom ≫ inclusion (Polynomial.map_dvd b d) := by
  have sq : IsPullback (projection (P.map b)) (rootMap P b) (Spec.map (ofHom b))
      (projection P) := (isPullback_spec_map P b).flip
  apply sq.hom_ext
  · rw [Category.assoc, rootFiberIso_fst, pullback.lift_fst, Category.comp_id,
      Category.assoc, inclusion_projection, rootFiberIso_fst]
  · have w : rootMap Q b ≫ inclusion d = inclusion (Polynomial.map_dvd b d) ≫ rootMap P b :=
      (isPullback_inclusion_map d b).w
    rw [Category.assoc, rootFiberIso_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
      hj, Category.assoc, ← w, ← Category.assoc _ (rootMap Q b), rootFiberIso_snd,
      Category.assoc]

include hj in
/-- 補題D.1・D.6 の根集合上の制限に使う逆同型の可換性。
二つの射影条件は `restrictionFiber_rootFiberIso` に渡す。 -/
theorem rootFiberIso_inv_restrictionFiber :
    (rootFiberIso h' x hb).inv ≫ restrictionFiber p q j e x =
      inclusion (Polynomial.map_dvd b d) ≫ (rootFiberIso h x hb).inv := by
  apply (cancel_mono (rootFiberIso h x hb).hom).mp
  rw [Category.assoc, restrictionFiber_rootFiberIso h x hb h' d j e hj,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

include hj in
/-- 補題D.1・D.6 の部分族への制限は、各幾何点で値集合の包含への前合成となる。
本文のモニック性と幾何点の代数閉性を双方の切断の同定に、整除を根の包含に使う。 -/
theorem rootSections_restrict [IsAlgClosed Ω] (hQ : Q.Monic)
    (s : LocallyConstant ↥(pullback x p) (ULift.{u+1} Λ)) :
    rootSections hQ h' x hb Λ (LocallyConstant.comapₗ Λ
      ⟨restrictionFiber p q j e x, (restrictionFiber p q j e x).continuous⟩ s) =
      rootSections hP h x hb Λ s ∘ Set.inclusion (values_mono d b) := by
  funext a
  rw [Function.comp_apply, rootSections_apply, rootSections_apply,
    ← comap_restrict_fiberPointsEquiv hP hQ d a]
  exact congrArg (fun k : Spec (.of (AdjoinRoot (Q.map b))) ⟶ pullback x p =>
    (s (k (fiberPointsEquiv hQ b a))).down)
    (rootFiberIso_inv_restrictionFiber h x hb h' d j e hj)

include hj in
/-- 補題D.1・D.6 の茎における制限公式。基底変更した閉埋込みの二つの射影条件と
モニック性の下で、順像の制限を `readFiber` と `rootSections` で値集合の制限に移す。 -/
theorem rootSections_readFiber_restrict [IsAlgClosed Ω] (hQ : Q.Monic)
    (s : stalk x (direct p Λ).val) :
    rootSections hQ h' x hb Λ (readFiber x q Λ
      ((point x).presheafFiber.map (restriction p q Λ j e).val s)) =
      rootSections hP h x hb Λ (readFiber x p Λ s) ∘ Set.inclusion (values_mono d b) := by
  rw [← ModuleCat.comp_apply, restriction_readFiber, ModuleCat.comp_apply]
  exact rootSections_restrict hP h x hb Λ h' d j e hj hQ (readFiber x p Λ s)

end SHIGURE.SmallEtale
