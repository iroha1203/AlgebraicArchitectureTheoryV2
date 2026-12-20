import Formal.SHIGURE.Part5.Numbering.NumberNil
import Formal.SHIGURE.Part5.Numbering.NumberPoint
import Formal.SHIGURE.Part5.Geometry.EtaleValues

/-!
# 命題D.9・定理16.32　幾何基点上の番号と相異なる根の値

## Implementation notes

幾何点で引き戻してから、冪零閉埋め込みの誘導する同相でファイバーの点を移す。
元の基底上の台空間だけでは剰余体の異なる埋め込みを区別できないためである。
補題D.6 の根の値からファイバーの点への同定を逆向きに使い、順像定数層の
切断を評価する点と番号付けに使う点との一致を示す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SHIGURE.SmallEtale SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U) (p : Z ⟶ U) (q : R ⟶ U) [IsFinite q]
  (i : R ⟶ Z) [IsClosedImmersion i] (hi : i ≫ p = q) (hn : IsNilpotent i.ker)

omit [IsFinite q] [IsAlgClosed Ω] in
include hn in
/-- 命題D.9 の閉埋め込みが幾何ファイバーに誘導する同相。
本文の冪零性から全射性を得て、補題D.6 の制限を与える射に適用する。 -/
theorem isHomeomorph_restrictionFiber : IsHomeomorph (restrictionFiber p q i hi x) := by
  haveI := surjective_of_isNilpotent_ker i hn
  apply isHomeomorph_of_isPullback (i := i) (b := pullback.snd x q) (a := pullback.snd x p)
  apply IsPullback.flip
  refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback x p)
  rw [pullback.lift_fst, Category.comp_id, hi]
  exact IsPullback.of_hasPullback x q

/-- 命題D.9 の幾何基点上の集合を、厚みを含むファイバーの点に同定する。
有限性と代数閉性は `points` に、冪零閉埋め込みは同相に使う。 -/
def nilPoints : Fiber x q ≃ ↥(pullback x p) :=
  (points x q).trans
    ((isHomeomorph_restrictionFiber x p q i hi hn).homeomorph _).toEquiv

/-- 命題D.9 の `nilPoints` は補題D.6 の制限に使う射そのもので点を移す。 -/
theorem nilPoints_apply (y : Fiber x q) :
    nilPoints x p q i hi hn y = restrictionFiber p q i hi x (points x q y) := rfl

/-- 命題D.9 の `nilPoints` の第一射影。体のスペクトラムの点は一意である。 -/
theorem nilPoints_fst (y : Fiber x q) :
    pullback.fst x p (nilPoints x p q i hi hn y) = IsLocalRing.closedPoint Ω :=
  Subsingleton.elim _ _

/-- 命題D.9 の `nilPoints` の第二射影。本文の基底上の閉埋め込みを
元の幾何点に合成して得る根スキームの点に一致する。 -/
theorem nilPoints_snd (y : Fiber x q) :
    pullback.snd x p (nilPoints x p q i hi hn y) = i (y.val (IsLocalRing.closedPoint Ω)) := by
  have e : restrictionFiber p q i hi x ≫ pullback.snd x p = pullback.snd x q ≫ i :=
    pullback.lift_snd _ _ _
  rw [nilPoints_apply, ← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply, points_snd]

variable {A : Type u} [CommRing A] {P₀ : Polynomial A}
  {j : Z ⟶ Spec (.of (AdjoinRoot P₀))} {t : U ⟶ Spec (.of A)}
  (hP : P₀.Monic) (h : IsPullback j p (projection P₀) t)
  {b : A →+* Ω} (hb : Spec.map (CommRingCat.ofHom b) = x ≫ t)

/-- 命題D.9 の幾何基点上の集合と相異なる根の全単射。
本文のモニック多項式の根スキームと幾何点の係数写像を補題D.6 の
引き戻し正方形 `h` と等式 `hb` で表し、冪零閉埋め込みに `nilPoints` を使う。 -/
def rootValues : Fiber x q ≃ values P₀ b :=
  (nilPoints x p q i hi hn).trans
    ((fiberPointsEquiv hP b).trans (rootFiberIso h x hb).schemeIsoToHomeo.symm.toEquiv).symm

/-- 命題D.9 の `rootValues` で読んだ根の評価点。
補題D.6 のモニック性と代数閉性から得た全単射の逆写像を計算する。 -/
theorem rootValues_point (y : Fiber x q) :
    (rootFiberIso h x hb).inv (fiberPointsEquiv hP b (rootValues x p q i hi hn hP h hb y)) =
      nilPoints x p q i hi hn y :=
  ((fiberPointsEquiv hP b).trans
    (rootFiberIso h x hb).schemeIsoToHomeo.symm.toEquiv).apply_symm_apply _

/-- 命題D.9 の番号付けによる評価と補題D.6 の根での評価との一致。
任意の診断係数環について、冪零閉埋め込みに沿う制限後の値を得る。 -/
theorem rootSections_rootValues (Λ : Type u) [Ring Λ]
    (s : LocallyConstant ↥(pullback x p) (ULift.{u+1} Λ)) (y : Fiber x q) :
    rootSections hP h x hb Λ s (rootValues x p q i hi hn hP h hb y) =
      (s (restrictionFiber p q i hi x (points x q y))).down := by
  rw [rootSections_apply, rootValues_point, nilPoints_apply]

end SHIGURE.Diagnostic.Numbering
