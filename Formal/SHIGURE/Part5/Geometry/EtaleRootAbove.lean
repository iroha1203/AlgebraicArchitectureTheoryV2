import Formal.SHIGURE.Part5.Geometry.EtaleRootFiber

/-!
# 補題D.1　近傍上の根代数への射と両射影

## Implementation notes

アフィン基底の上で取った係数変更を、一般の基底上の近傍から参照する。近傍自体がアフィンであることを要求せず、二つの射影とその可換性で射を指定する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {A : Type u} [CommRing A] {P : Polynomial A}
  {Z B : Scheme.{u}} {p : Z ⟶ B} {i : Z ⟶ Spec (.of (AdjoinRoot P))} {t : B ⟶ Spec (.of A)}
  (h : IsPullback i p (projection P) t)

variable {D : Type u} [CommRing D] [Algebra A D] {U : B.Etale}
  {r : (overBase U).left ⟶ Spec (.of D)}
  (hr : r ≫ Spec.map (ofHom (algebraMap A D)) = (overBase U).hom ≫ t)

/-- 補題D.1・D.6 の近傍上から D に係数変更した根スキームへの比較射。
近傍の構造射と r の合成条件 hr を使う。 -/
def aboveRoot : above p U ⟶ Spec (.of (AdjoinRoot (P.map (algebraMap A D)))) :=
  (isPullback_spec_map P (algebraMap A D)).flip.lift (changeFst p U ≫ r)
    ((overBase ((change p).obj U)).hom ≫ i) (by
      rw [Category.assoc, hr, ← Category.assoc, (change_isPullback p U).w,
        Category.assoc, Category.assoc, ← h.w]
      rfl)

/-- 補題D.6 の近傍とパラメータ環への射影の整合。 -/
theorem aboveRoot_fst : aboveRoot h hr ≫ projection (P.map (algebraMap A D)) =
    changeFst p U ≫ r :=
  (isPullback_spec_map P (algebraMap A D)).flip.lift_fst _ _ _

/-- 補題D.6 の元の根スキームへの射影の整合。 -/
theorem aboveRoot_snd : aboveRoot h hr ≫ rootMap P (algebraMap A D) =
    (overBase ((change p).obj U)).hom ≫ i :=
  (isPullback_spec_map P (algebraMap A D)).flip.lift_snd _ _ _

end SHIGURE.SmallEtale
