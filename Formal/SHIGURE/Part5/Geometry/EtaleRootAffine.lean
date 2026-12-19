import Formal.SHIGURE.Part5.Geometry.EtaleRootChange

/-!
# 補題D.1　アフィン基底での相異なる値への同型

## Implementation notes

幾何点から係数準同型を復元し、元のアフィン基底に対する恒等引き戻しに茎の同型を適用する。一次因子の積の場合は多項式の根集合を実現値の像で添字付け直し、同じ値を取る添字を一つにまとめる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {A Ω : Type u} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ Spec (.of A)) (Λ : Type u) [Ring Λ]

omit [IsAlgClosed Ω] in
/-- 補題D.1 のアフィン幾何点を決める係数準同型。 -/
def atPoint : A →+* Ω := (Spec.preimage x).hom

omit [IsAlgClosed Ω] in
/-- 補題D.1 の幾何点の復元。 -/
theorem spec_atPoint : Spec.map (ofHom (atPoint x)) = x :=
  Spec.map_preimage _

omit [IsAlgClosed Ω] in
/-- 補題D.6 の根の構造射を元の基底に引き戻す恒等正方形。 -/
theorem affineSquare (P : Polynomial A) :
    IsPullback (𝟙 _) (projection P) (projection P) (𝟙 _) :=
  IsPullback.of_id_fst

/-- 補題D.6 の任意の幾何点の茎から相異なる根上の関数への同型。 -/
def affineStalk {P : Polynomial A} (hP : P.Monic) :
    stalk x (direct (projection P) Λ).val ≃ₗ[Λ] (values P (atPoint x) → Λ) :=
  rootStalk (affineSquare P) x ((spec_atPoint x).trans (Category.comp_id _).symm) hP Λ

/-- 補題D.6 のアフィン基底における茎の評価を、幾何ファイバーの切断から計算する。 -/
theorem affineStalk_apply {P : Polynomial A} (hP : P.Monic)
    (s : stalk x (direct (projection P) Λ).val) :
    affineStalk x Λ hP s =
      rootSections hP (affineSquare P) x ((spec_atPoint x).trans (Category.comp_id _).symm) Λ
        (readFiber x (projection P) Λ s) := rfl

/-- 補題D.6 の茎の同型は整除による閉埋込みの制限と可換。 -/
theorem affineStalk_restrict {P Q : Polynomial A} (hP : P.Monic) (hQ : Q.Monic)
    (d : Q ∣ P) (s : stalk x (direct (projection P) Λ).val) :
    affineStalk x Λ hQ ((point x).presheafFiber.map
      (restriction (projection P) (projection Q) Λ (inclusion d) (inclusion_projection d)).val s) =
      affineStalk x Λ hP s ∘ Set.inclusion (values_mono d (atPoint x)) := by
  rw [affineStalk_apply, affineStalk_apply]
  exact rootSections_readFiber_restrict hP (affineSquare P) x
    ((spec_atPoint x).trans (Category.comp_id _).symm) Λ (affineSquare Q) d
    (inclusion d) (inclusion_projection d) ((Category.comp_id _).trans (Category.id_comp _).symm) hQ s

variable {I : Type*} [Fintype I] (f : I → A)

/-- 補題D.1 の一次因子の積での茎の同型。添字は重複を除いた値集合。 -/
def splitStalk : stalk x (direct (projection (split f)) Λ).val ≃ₗ[Λ]
    (Set.range (atPoint x ∘ f) → Λ) :=
  (affineStalk x Λ (split_monic f)).trans
    (LinearEquiv.funCongrLeft Λ Λ (Equiv.setCongr (values_split f (atPoint x))).symm)

/-- 補題D.1 の値での評価は、同じ根に対応する幾何ファイバーでの評価である。 -/
theorem splitStalk_apply (s : stalk x (direct (projection (split f)) Λ).val)
    (a : Set.range (atPoint x ∘ f)) :
    splitStalk x Λ f s a = affineStalk x Λ (split_monic f) s
      ⟨a.val, (show a.val ∈ values (split f) (atPoint x) by rw [values_split]; exact a.property)⟩ := rfl

end SHIGURE.SmallEtale
