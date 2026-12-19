import Formal.SHIGURE.Part5.Geometry.EtaleFiber
import Formal.SHIGURE.Part5.Geometry.RootScheme
import Formal.SHIGURE.Part5.Geometry.RootEvaluation

/-!
# 補題D.1　任意の基底での根の幾何ファイバー

## Implementation notes

基底をアフィンに限定せず、アフィン基底上の根スキームを引き戻した正方形を一つ固定する。幾何点における代数表示はこの正方形と係数変更の正方形の普遍性から得る。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {A Ω : Type u} [CommRing A] [Field Ω] {P : Polynomial A}
  {Z B : Scheme.{u}} {p : Z ⟶ B} {i : Z ⟶ Spec (.of (AdjoinRoot P))} {t : B ⟶ Spec (.of A)}
  (h : IsPullback i p (projection P) t) (x : Spec (.of Ω) ⟶ B)
  {b : A →+* Ω} (hb : Spec.map (ofHom b) = x ≫ t)

/-- 補題D.6 の係数変更で得られる根スキームの射。 -/
abbrev rootMap (P : Polynomial A) {D : Type u} [CommRing D] (g : A →+* D) :=
  Spec.map (ofHom (AdjoinRoot.map g P (P.map g) dvd_rfl))

include h hb in
/-- 補題D.6 の任意の基底上の幾何ファイバーを構造射の引き戻しとして記述する。 -/
theorem rootFiber_square :
    IsPullback (pullback.fst x p) (pullback.snd x p ≫ i) (Spec.map (ofHom b)) (projection P) := by
  rw [hb]
  exact (IsPullback.of_hasPullback x p).paste_vert h.flip

/-- 補題D.1・D.6 の幾何ファイバーを係数変更した根代数のスペクトラムと同定する。 -/
def rootFiberIso :
    pullback x p ≅ Spec (.of (AdjoinRoot (P.map b))) :=
  (rootFiber_square h x hb).isoIsPullback _ _ (isPullback_spec_map P b).flip

/-- 補題D.6 の同型の体上への射影。 -/
theorem rootFiberIso_fst :
    (rootFiberIso h x hb).hom ≫ projection (P.map b) = pullback.fst x p :=
  (rootFiber_square h x hb).isoIsPullback_hom_fst _ _ (isPullback_spec_map P b).flip

/-- 補題D.6 の同型の元の根スキームへの射影。 -/
theorem rootFiberIso_snd :
    (rootFiberIso h x hb).hom ≫ rootMap P b = pullback.snd x p ≫ i :=
  (rootFiber_square h x hb).isoIsPullback_hom_snd _ _ (isPullback_spec_map P b).flip

include h hb in
/-- 補題D.6 のモニック性により、幾何ファイバーは有限集合となる。 -/
theorem finite_rootFiber (hP : P.Monic) : Finite ↥(pullback x p) := by
  have := (hP.map b).finite_adjoinRoot
  have := IsArtinianRing.of_finite Ω (AdjoinRoot (P.map b))
  haveI : Finite (PrimeSpectrum (AdjoinRoot (P.map b))) := by infer_instance
  haveI : Finite ↥(Spec (.of (AdjoinRoot (P.map b)))) :=
    inferInstanceAs (Finite (PrimeSpectrum (AdjoinRoot (P.map b))))
  exact Finite.of_injective _ (rootFiberIso h x hb).hom.homeomorph.injective

end SHIGURE.SmallEtale
