import Formal.SHIGURE.Part5.Geometry.EtaleSingleton
import Formal.SHIGURE.Part5.Geometry.EtaleValues
import Formal.SHIGURE.Part5.Geometry.EtaleInjective
import Formal.SHIGURE.Part5.Geometry.EtaleSeparate

/-!
# 補題D.1　根スキームの定数層の順像の茎

## Implementation notes

幾何ファイバー上一点ずつ開閉集合を持ち上げて切断を作り、普遍閉性からその芽の一意性を得る。モニック多項式が分裂するという仮定を置かずに、補題D.1 と補題D.6 の双方で同じ評価を用いる。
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

variable [IsAlgClosed Ω] (hP : P.Monic) (Λ : Type u) [Ring Λ]

include h hP in
/-- 補題D.6 の任意の基底へ引き戻した有限根スキームでも、芽から幾何ファイバーの
切断への制限は同型。モニック性は有限射と冪等元の持ち上げに使う。 -/
theorem isIso_readFiber : IsIso (readFiber x p Λ) := by
  haveI : IsFinite p := MorphismProperty.of_isPullback (P := @IsFinite)
    h (isFinite_projection hP)
  let b := (Spec.preimage (x ≫ t)).hom
  letI := b.toAlgebra
  have he : Spec.map (ofHom (algebraMap A Ω)) = x ≫ t := Spec.map_preimage _
  haveI := finite_rootFiber h x he hP
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨readFiber_injective x p Λ, readFiber_surjective_of_singletons x p Λ
      (root_singleton h x he hP)⟩

/-- 補題D.1・D.6 の茎の同型。幾何点との整合 hb を満たす係数写像 b での
相異なる根の集合上に、診断係数環の値を一つずつ取る。 -/
def rootStalk : stalk x (direct p Λ).val ≃ₗ[Λ] (values P b → Λ) :=
  (LinearEquiv.ofBijective (readFiber x p Λ).hom
    ((ConcreteCategory.isIso_iff_bijective _).mp (isIso_readFiber h x hP Λ))).trans
    (rootSections hP h x hb Λ)

/-- 補題D.6 の同型を具体的な茎の元に適用する計算則。 -/
theorem rootStalk_apply (s : stalk x (direct p Λ).val) :
    rootStalk h x hb hP Λ s = rootSections hP h x hb Λ (readFiber x p Λ s) := rfl

end SHIGURE.SmallEtale
