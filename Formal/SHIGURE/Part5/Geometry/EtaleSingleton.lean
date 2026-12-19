import Formal.SHIGURE.Part5.Geometry.EtaleRootAbove
import Formal.SHIGURE.Part5.Geometry.EtaleParameter
import Formal.SHIGURE.Part5.Geometry.RootClopen
import Formal.SHIGURE.Part5.Geometry.RootComposition

/-!
# 補題D.1　一点を分離するエタール近傍

## Implementation notes

冪等元を分類するパラメータ環を元のアフィン基底上で構成してから任意の基底へ引き戻す。幾何点上の係数を読み直すときは両射影の可換性を用いるため、パラメータの延長を大域的に選ぶ必要がない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {A Ω : Type u} [CommRing A] [Field Ω] {P : Polynomial A}
  {Z B : Scheme.{u}} {p : Z ⟶ B} {i : Z ⟶ Spec (.of (AdjoinRoot P))} {t : B ⟶ Spec (.of A)}
  (h : IsPullback i p (projection P) t) (x : Spec (.of Ω) ⟶ B)
  [Algebra A Ω] (hb : Spec.map (ofHom (algebraMap A Ω)) = x ≫ t)

/-- 補題D.6 のパラメータ上の開閉集合を幾何ファイバーへ戻す二つの方法は一致する。
hr と hy は幾何点を持ち上げた近傍での射影の条件。 -/
theorem fiberTo_aboveRoot {D : Type u} [CommRing D] [Algebra A D] (f : D →ₐ[A] Ω)
    {U : B.Etale} (y : (lifts x).obj U) {r : (overBase U).left ⟶ Spec (.of D)}
    (hr : r ≫ Spec.map (ofHom (algebraMap A D)) = (overBase U).hom ≫ t)
    (hy : arrow x y ≫ r = Spec.map (ofHom f.toRingHom)) :
    fiberTo x p y ≫ aboveRoot h hr = (rootFiberIso h x hb).hom ≫ parameterMap P f := by
  have sq : IsPullback (projection (P.map (algebraMap A D))) (rootMap P (algebraMap A D))
      (Spec.map (ofHom (algebraMap A D))) (projection P) :=
    (isPullback_spec_map P (algebraMap A D)).flip
  apply sq.hom_ext
  · rw [Category.assoc, aboveRoot_fst, ← Category.assoc, fiberTo_fst, Category.assoc, hy,
      Category.assoc, parameterMap_fst, ← Category.assoc, rootFiberIso_fst]
  · rw [Category.assoc, aboveRoot_snd, ← Category.assoc, fiberTo_snd, Category.assoc,
      parameterMap_snd, rootFiberIso_snd]

include h hb in
/-- 補題D.1・D.6 の幾何ファイバーの各点は、ある近傍上の開閉集合で切り出せる。
モニック性から有限自由性とファイバーの離散性を得る。 -/
theorem root_singleton (hP : P.Monic) (a : ↥(pullback x p)) :
    ∃ (U : B.Etale) (y : (lifts x).obj U) (s : Set (above p U)),
      IsClopen s ∧ fiberTo x p y ⁻¹' s = {a} := by
  let e := rootFiberIso h x hb
  let D := Parameter (AdjoinRoot.powerBasis' hP).basis
  obtain ⟨het,f,s,hs,he⟩ := exists_clopen_lift hP (e.hom a)
  letI : Algebra.Etale A D := het
  obtain ⟨U,y,r,hr,hy⟩ := exists_parameter t x hb D f
  let S : Set ↥(Spec (.of (AdjoinRoot (P.map (algebraMap A D))))) := s
  have hS : IsClopen S := hs
  have he' : parameterMap P f ⁻¹' S = {e.hom a} := he
  refine ⟨U,y,aboveRoot h hr ⁻¹' S,hS.preimage (aboveRoot h hr).continuous,?_⟩
  change (fiberTo x p y ≫ aboveRoot h hr) ⁻¹' S = _
  rw [fiberTo_aboveRoot h x hb f y hr hy]
  change e.hom ⁻¹' (parameterMap P f ⁻¹' S) = _
  rw [he']
  ext z
  exact e.hom.homeomorph.injective.eq_iff

end SHIGURE.SmallEtale
