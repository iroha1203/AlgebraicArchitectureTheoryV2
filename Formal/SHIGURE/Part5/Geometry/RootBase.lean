import Formal.SHIGURE.Part5.Geometry.EtaleSubfamily

/-!
# 構成16.8・D.7　基底スキーム上の有限根スキーム

## Implementation notes

大域係数を使う場合は構造射に基底から大域関数環のスペクトラムへの射を取る。
チャート上での表示も扱うため、任意のアフィンスキームへの射を使って有限根スキームを引き戻す。
この選択により、非アフィンな重なり上でも同じ二つの射影を使える。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A : Type u} [CommRing A] {B : Scheme.{u}} (t : B ⟶ Spec (.of A)) {P Q R : A[X]}

/-- 補題D.6 の相対根スキーム。係数を与える射に沿った引き戻しで定める。 -/
abbrev scheme (P : A[X]) := pullback (projection P) t

/-- 構成16.8 の根スキームの射影。 -/
abbrev display (P : A[X]) : scheme t P ⟶ B := pullback.snd _ _

/-- 補題D.6 のアフィン根スキームへの射。 -/
abbrev toModel (P : A[X]) : scheme t P ⟶ Spec (.of (AdjoinRoot P)) := pullback.fst _ _

/-- 補題D.6 の茎と基底変更に使う引き戻し正方形。 -/
theorem square (P : A[X]) : IsPullback (toModel t P) (display t P) (projection P) t :=
  IsPullback.of_hasPullback _ _

/-- 補題D.6 のモニック性から任意の基底上で有限射となる。 -/
theorem finite_display (h : P.Monic) : IsFinite (display t P) := by
  letI := isFinite_projection h
  exact inferInstanceAs (IsFinite (pullback.snd (projection P) t))

/-- 構成D.7 の部分族から得られる整除に沿って根スキームを包含する。 -/
def embed (h : Q ∣ P) : scheme t Q ⟶ scheme t P :=
  (square t P).lift (toModel t Q ≫ inclusion h) (display t Q)
    (by rw [Category.assoc, inclusion_projection, (square t Q).w])

/-- 構成D.7 の包含は元のアフィン表示で整除による包含に一致する。 -/
theorem embed_model (h : Q ∣ P) :
    embed t h ≫ toModel t P = toModel t Q ≫ inclusion h := (square t P).lift_fst _ _ _

/-- 構成D.7 の包含は基底上の射。 -/
theorem embed_display (h : Q ∣ P) :
    embed t h ≫ display t P = display t Q := (square t P).lift_snd _ _ _

/-- 構成16.8 の包含の恒等則。 -/
theorem embed_refl (P : A[X]) : embed t (dvd_refl P) = 𝟙 _ := by
  apply (square t P).hom_ext
  · rw [embed_model, inclusion_refl, Category.comp_id, Category.id_comp]
  · rw [embed_display, Category.id_comp]

/-- 構成16.8 の二段の包含の合成。面から頂点への二通りの経路の比較に用いる。 -/
theorem embed_comp (h : Q ∣ P) (k : R ∣ Q) :
    embed t k ≫ embed t h = embed t (k.trans h) := by
  apply (square t P).hom_ext
  · rw [Category.assoc, embed_model, ← Category.assoc, embed_model, Category.assoc,
      inclusion_comp, embed_model]
  · rw [Category.assoc, embed_display, embed_display, embed_display]

end SHIGURE.Diagnostic.RootFamily
