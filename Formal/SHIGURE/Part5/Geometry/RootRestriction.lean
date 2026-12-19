import Formal.SHIGURE.Part5.Geometry.RootPolynomial

/-!
# 補題D.1・D.6　有限根スキームの閉埋込みを与える商写像

## Implementation notes

整除による制限には mathlib の `AdjoinRoot.algHomOfDvd` を使い、異なる係数環の間の
`AdjoinRoot.map` と合成するため環準同型として扱う。部分族は添字の埋込みで指定する。
値の集合の包含だけを使うと、同じ因子の重複度を商代数に反映できないためである。
以下では補題D.6 の可換環上で整除だけを使い、モニック性や次数の条件を要しない。
-/

open Polynomial
noncomputable section
namespace SHIGURE.FiniteRoot

variable {A B : Type*} [CommRing A] [CommRing B] {P Q R : A[X]}

/-- 補題D.6 の整除による閉埋込みに対応する根代数の制限射。 -/
def restrict (h : Q ∣ P) : AdjoinRoot P →+* AdjoinRoot Q :=
  (AdjoinRoot.algHomOfDvd A P Q h).toRingHom

/-- 補題D.6 の整除から得た `restrict` の係数上での作用。 -/
theorem restrict_of (h : Q ∣ P) (a : A) :
    restrict h (AdjoinRoot.of P a) = AdjoinRoot.of Q a :=
  (AdjoinRoot.algHomOfDvd A P Q h).commutes a

/-- 補題D.6 の閉埋込みが基底上の射となるための `restrict` の合成公式。 -/
theorem restrict_comp_of (h : Q ∣ P) :
    (restrict h).comp (AdjoinRoot.of P) = AdjoinRoot.of Q :=
  RingHom.ext (restrict_of h)

/-- 補題D.6 の根集合の包含に対応し、整除から得た `restrict` は根の座標を保つ。 -/
theorem restrict_root (h : Q ∣ P) :
    restrict h (AdjoinRoot.root P) = AdjoinRoot.root Q :=
  AdjoinRoot.algHomOfDvd_root P Q h

/-- 補題D.6 の整除による `restrict` は同じ多項式代表を使って計算できる。 -/
theorem restrict_mk (h : Q ∣ P) (F : A[X]) :
    restrict h (AdjoinRoot.mk P F) = AdjoinRoot.mk Q F := by
  change AdjoinRoot.algHomOfDvd A P Q h (AdjoinRoot.mk P F) = _
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, AdjoinRoot.algHomOfDvd_root,
    AdjoinRoot.aeval_eq]

/-- 補題D.6 の整除から、アフィン上で閉埋込みを与える全射性が従う。 -/
theorem restrict_surjective (h : Q ∣ P) : Function.Surjective (restrict h) := by
  intro x
  obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨AdjoinRoot.mk P F, restrict_mk h F⟩

/-- 補題D.6 で同じ多項式への制限は恒等射になる。 -/
theorem restrict_refl (P : A[X]) :
    restrict (dvd_refl P) = RingHom.id (AdjoinRoot P) := by
  exact AdjoinRoot.ringHom_ext (restrict_comp_of _) (restrict_root _)

/-- 補題D.6 の整除が二段あるときの `restrict` の合成則。 -/
theorem restrict_comp (h : Q ∣ P) (k : R ∣ Q) :
    (restrict k).comp (restrict h) = restrict (k.trans h) := by
  ext <;> simp only [RingHom.comp_apply, restrict_of, restrict_root]

/-- 補題D.6 の整除による制限と任意の係数変更の可換性。変更後の整除は
`Polynomial.map_dvd` で得る。 -/
theorem restrict_map (h : Q ∣ P) (g : A →+* B) :
    (restrict (Polynomial.map_dvd g h)).comp (AdjoinRoot.map g P (P.map g) dvd_rfl) =
      (AdjoinRoot.map g Q (Q.map g) dvd_rfl).comp (restrict h) := by
  ext <;> simp only [RingHom.comp_apply, restrict_of, restrict_root,
    AdjoinRoot.map_of, AdjoinRoot.map_root]

/-- 補題D.1 の有限族とその任意の部分族から、補題D.6 の整除条件を得る。
部分族の添字の埋込みは空族も許す。 -/
theorem split_dvd_split {I J : Type*} [Fintype I] [Fintype J] (f : I → A) (e : J ↪ I) :
    split (f ∘ e) ∣ split f := by
  simpa only [split_eq_prod, Finset.prod_map, Function.comp_apply] using
    Finset.prod_dvd_prod_of_subset (Finset.univ.map e) Finset.univ
      (fun i => X - C (f i)) (Finset.subset_univ _)

end SHIGURE.FiniteRoot
