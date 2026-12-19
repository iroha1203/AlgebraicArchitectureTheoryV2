import Formal.SHIGURE.Part5.Geometry.RootLift
import Formal.SHIGURE.Part5.Geometry.RootEvaluation

/-!
# 補題D.1・D.6　幾何ファイバーの一点を切り出す開閉集合

## Implementation notes

ファイバー上の開閉集合を冪等元の基本開集合で表し、冪等元を分類するエタール代数へ
持ち上げる。基底上での根の番号付けを選ぶと分裂しない多項式を扱えないため、
点を取り出す最後の段階だけで体上のスペクトラムの離散性を用いる。
-/

open Polynomial
namespace SHIGURE.FiniteRoot

variable {A : Type*} [CommRing A] {P : A[X]} (h : P.Monic)

/-- 補題D.6 の開閉集合の降下。任意の係数代数上の開閉集合は冪等元に対応する。
モニック性から得た冪基底と `exists_etale_lift` を使い、その冪等元を持ち上げる。 -/
theorem exists_clopen_preimage {B : Type*} [CommRing B] [Algebra A B]
    {t : Set (PrimeSpectrum (AdjoinRoot (P.map (algebraMap A B))))} (ht : IsClopen t) :
    let D := Parameter (AdjoinRoot.powerBasis' h).basis
    Algebra.Etale A D ∧
      ∃ (f : D →ₐ[A] B) (s : Set (PrimeSpectrum (AdjoinRoot (P.map (algebraMap A D))))),
        IsClopen s ∧
          PrimeSpectrum.comap (AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f)) ⁻¹' s = t := by
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp ht
  obtain ⟨hD, f, z, hz, hz'⟩ := exists_etale_lift h e he
  refine ⟨hD, f, PrimeSpectrum.basicOpen z, PrimeSpectrum.isClopen_iff.mpr ⟨z, hz, rfl⟩, ?_⟩
  rw [← hz']
  rfl

/-- 補題D.1・D.6 の全射性に使う一点の持ち上げ。体上のモニック多項式の
根代数は Artin 環であり、`discreteTopology` により各一点集合が開閉となる。 -/
theorem exists_clopen_lift {Ω : Type*} [Field Ω] [Algebra A Ω]
    (a : PrimeSpectrum (AdjoinRoot (P.map (algebraMap A Ω)))) :
    let D := Parameter (AdjoinRoot.powerBasis' h).basis
    Algebra.Etale A D ∧
      ∃ (f : D →ₐ[A] Ω) (s : Set (PrimeSpectrum (AdjoinRoot (P.map (algebraMap A D))))),
        IsClopen s ∧
          PrimeSpectrum.comap (AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f)) ⁻¹' s = {a} := by
  haveI := discreteTopology (h.map (algebraMap A Ω))
  exact exists_clopen_preimage h (isClopen_discrete {a})

end SHIGURE.FiniteRoot
