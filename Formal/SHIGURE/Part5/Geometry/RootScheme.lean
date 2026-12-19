import Formal.SHIGURE.Part5.Geometry.RootSquare
import Formal.SHIGURE.Part5.Geometry.RootRestriction
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# 補題D.1・D.6　アフィン基底上の有限根スキーム

## Implementation notes

幾何点の集合からスキームを作ると重根の厚みが失われる。そこで根代数のスペクトラムを
そのまま用い、構造射と整除による射を `Spec.map` で定義する。この表示では商写像の
全射性から閉埋込みが従い、基底変更後の包含も `restrict_map` で比較できる。
-/

open Polynomial CategoryTheory CommRingCat AlgebraicGeometry

noncomputable section
namespace SHIGURE.FiniteRoot

universe u
variable {A B : Type u} [CommRing A] [CommRing B] {P Q R : A[X]}

/-- 補題D.6 のアフィン表示における根スキームの構造射。任意の可換環上で定義する。 -/
def projection (P : A[X]) : Spec (.of (AdjoinRoot P)) ⟶ Spec (.of A) :=
  Spec.map (ofHom (AdjoinRoot.of P))

/-- 補題D.6 のモニック性から根代数の有限性を得て、構造射の有限性を示す。 -/
theorem isFinite_projection (h : P.Monic) : IsFinite (projection P) := by
  apply (IsFinite.SpecMap_iff (ofHom (AdjoinRoot.of P))).mpr
  exact RingHom.finite_algebraMap.mpr (finite_free h).1

/-- 補題D.6 の整除から得られる根スキームの射。閉埋込みの向きは商写像と逆になる。 -/
def inclusion (h : Q ∣ P) : Spec (.of (AdjoinRoot Q)) ⟶ Spec (.of (AdjoinRoot P)) :=
  Spec.map (ofHom (restrict h))

/-- 補題D.6 の整除のみで `restrict_surjective` が成立するため、包含は閉埋込みになる。 -/
theorem isClosedImmersion_inclusion (h : Q ∣ P) : IsClosedImmersion (inclusion h) :=
  IsClosedImmersion.spec_of_surjective (ofHom (restrict h)) (restrict_surjective h)

/-- 補題D.6 の閉埋込みは係数環上で定義され、構造射と可換である。 -/
theorem inclusion_projection (h : Q ∣ P) : inclusion h ≫ projection P = projection Q := by
  rw [inclusion, projection, projection, ← Spec.map_comp, ← ofHom_comp, restrict_comp_of]

/-- 補題D.6 の整除による制限の恒等則。多項式を変えない場合を扱う。 -/
theorem inclusion_refl (P : A[X]) : inclusion (dvd_refl P) = 𝟙 _ := by
  rw [inclusion, restrict_refl, ofHom_id, Spec.map_id]

/-- 補題D.6・構成D.7 の入れ子の支持に対応する二段の整除では閉埋込みが合成される。 -/
theorem inclusion_comp (h : Q ∣ P) (k : R ∣ Q) :
    inclusion k ≫ inclusion h = inclusion (k.trans h) := by
  rw [inclusion, inclusion, inclusion, ← Spec.map_comp, ← ofHom_comp, restrict_comp]

/-- 補題D.6 の閉埋込みのアフィン基底変更。任意の係数変更と整除を入力とし、
新しい基底での整除は `Polynomial.map_dvd` から得る。 -/
theorem isPullback_inclusion_map (h : Q ∣ P) (b : A →+* B) :
    IsPullback (Spec.map (ofHom (AdjoinRoot.map b Q (Q.map b) dvd_rfl)))
      (inclusion (Polynomial.map_dvd b h)) (inclusion h)
      (Spec.map (ofHom (AdjoinRoot.map b P (P.map b) dvd_rfl))) := by
  have hp : IsPullback (Spec.map (ofHom (AdjoinRoot.map b P (P.map b) dvd_rfl)))
      (projection (P.map b)) (projection P) (Spec.map (ofHom b)) := isPullback_spec_map P b
  refine IsPullback.of_bot ?_ ?_ hp
  · rw [inclusion_projection, inclusion_projection]
    exact isPullback_spec_map Q b
  · rw [inclusion, inclusion, ← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp,
      restrict_map]

/-- 補題D.6 の定数多項式 1 の商は零環となるので、任意の係数環で根スキームは空。 -/
theorem isEmpty_spec_one (A : Type u) [CommRing A] :
    IsEmpty (Spec (.of (AdjoinRoot (1 : A[X])))) := by
  haveI : Subsingleton (AdjoinRoot (1 : A[X])) := by
    apply subsingleton_of_zero_eq_one
    exact AdjoinRoot.mk_self.symm.trans (map_one (AdjoinRoot.mk (1 : A[X])))
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (AdjoinRoot (1 : A[X]))))

variable {I J : Type*} [Fintype I] [Fintype J]

/-- 補題D.1 の任意の有限族では一次因子の積がモニックとなるので構造射は有限。 -/
theorem isFinite_projection_split (f : I → A) : IsFinite (projection (split f)) :=
  isFinite_projection (split_monic f)

/-- 補題D.1 の部分族の添字の埋込みから、基底上の閉埋込みを得る。 -/
theorem inclusion_split (f : I → A) (e : J ↪ I) :
    IsClosedImmersion (inclusion (split_dvd_split f e)) ∧
      inclusion (split_dvd_split f e) ≫ projection (split f) = projection (split (f ∘ e)) :=
  ⟨isClosedImmersion_inclusion _, inclusion_projection _⟩

/-- 補題D.1 の空族では空積が 1 となり、根スキームは空になる。 -/
theorem isEmpty_spec_split [IsEmpty I] (f : I → A) :
    IsEmpty (Spec (.of (AdjoinRoot (split f)))) := by
  rw [split_empty]
  exact isEmpty_spec_one A

end SHIGURE.FiniteRoot
