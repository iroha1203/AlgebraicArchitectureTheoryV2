import Formal.SHIGURE.Part5.Geometry.EtaleRootStalk
import Formal.SHIGURE.Part5.Geometry.EtaleCompare

/-!
# 補題D.1　有限根スキームの任意の基底変更

## Implementation notes

標準比較射の茎での計算を、幾何点から元のアフィン基底への一つの係数写像で比較する。基底変更後にも同じ多項式の引き戻しとしての表示が残るので、比較射を反復して使える。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {A Ω : Type u} [CommRing A] [Field Ω] {P : Polynomial A}
  {Z B : Scheme.{u}} {p : Z ⟶ B} {i : Z ⟶ Spec (.of (AdjoinRoot P))} {t : B ⟶ Spec (.of A)}
  (h : IsPullback i p (projection P) t)
  {B' Z' : Scheme.{u}} {j : Z' ⟶ Z} {q : Z' ⟶ B'} {g : B' ⟶ B}
  (k : IsPullback j q p g) (hP : P.Monic) (Λ : Type u) [Ring Λ]
attribute [local instance] hasSheafifyModule

include h hP in
/-- 補題D.1・D.6 の任意の基底射に対する標準比較射は同型である。 -/
theorem isIso_root_compare : IsIso (compare k Λ) := by
  apply (isIso_iff_stalk _).mpr
  intro Ω _ _ x
  haveI := isIso_readFiber h (x ≫ g) hP Λ
  haveI := isIso_readFiber (k.paste_horiz h) x hP Λ
  exact isIso_stalk_compare k Λ x

/-- 補題D.1・D.6 の有限根スキームの順像の基底変更同型。 -/
def rootChange :
    ((change g).sheafPullback (ModuleCat.{u+1} Λ)
      B.smallEtaleTopology B'.smallEtaleTopology).obj (direct p Λ) ≅ direct q Λ :=
  letI := isIso_root_compare h k hP Λ
  asIso (compare k Λ)

/-- 補題D.1 の基底変更同型の順向きは局所定数切断による標準比較。 -/
theorem rootChange_hom : (rootChange h k hP Λ).hom = compare k Λ := rfl

variable (x : Spec (.of Ω) ⟶ B') {b : A →+* Ω}
  (hb : Spec.map (ofHom b) = (x ≫ g) ≫ t)

/-- 補題D.6 の二つの幾何ファイバーから同じ根代数への射は一致する。 -/
theorem compareFiber_rootFiberIso :
    (compareFiber k x).hom ≫ (rootFiberIso h (x ≫ g) hb).hom =
      (rootFiberIso (k.paste_horiz h) x (hb.trans (Category.assoc _ _ _))).hom := by
  have sq : IsPullback (projection (P.map b)) (rootMap P b) (Spec.map (ofHom b)) (projection P) :=
    (isPullback_spec_map P b).flip
  apply sq.hom_ext
  · rw [Category.assoc, rootFiberIso_fst, rootFiberIso_fst, compareFiber_fst]
  · rw [Category.assoc, rootFiberIso_snd, rootFiberIso_snd, ← Category.assoc,
      compareFiber_snd, Category.assoc]

/-- 補題D.1・D.6 の基底変更は、幾何点の茎で相異なる根の各値をそのまま保つ。 -/
theorem rootStalk_change [IsAlgClosed Ω] (s : stalk (x ≫ g) (direct p Λ).val) :
    rootStalk (k.paste_horiz h) x (hb.trans (Category.assoc _ _ _)) hP Λ
      (((inverseFiberIso g x).hom.app (direct p Λ) ≫
        (point x).sheafFiber.map (rootChange h k hP Λ).hom) s) =
      rootStalk h (x ≫ g) hb hP Λ s := by
  rw [rootStalk_apply, rootStalk_apply, rootChange_hom]
  erw [← ModuleCat.comp_apply,
    Category.assoc _ _ (readFiber x q Λ), compare_readFiber, ModuleCat.comp_apply]
  funext a
  rw [rootSections_apply, rootSections_apply]
  have he :
      (rootFiberIso (k.paste_horiz h) x (hb.trans (Category.assoc _ _ _))).inv ≫
        (compareFiber k x).hom = (rootFiberIso h (x ≫ g) hb).inv := by
    rw [← cancel_mono (rootFiberIso h (x ≫ g) hb).hom, Category.assoc _ (compareFiber k x).hom,
      compareFiber_rootFiberIso, Iso.inv_hom_id, Iso.inv_hom_id]
  exact congrArg (fun f : Spec (.of (AdjoinRoot (P.map b))) ⟶ pullback (x ≫ g) p =>
    (readFiber (x ≫ g) p Λ s (f (fiberPointsEquiv hP b a))).down) he

end SHIGURE.SmallEtale
