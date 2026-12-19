import Formal.SHIGURE.Part5.Geometry.EtaleRootFiber
import Formal.SHIGURE.Part5.Geometry.EtaleRefine

/-!
# 補題D.1・D.6　根を分離するための étale 近傍

## Implementation notes

係数環上の étale 代数を、任意の基底への引き戻しで近傍に変える。
根の族の基底変更に使うため、`exists_refinement` の大域切断上での等式に代えて
スペクトラムへの射とその合成等式を与える。この表示なら `rootFiberIso` と
同じ幾何点のまま、近傍への制限と体への特殊化を比較できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat

noncomputable section
universe u

namespace SHIGURE.SmallEtale

/-- 補題D.1・D.6 の根の分離に使う `lifts` の補助補題。
`hb` は本文の幾何点での係数の特殊化を表す。根を分離するために選んだ
étale 代数とその点 `f` を入力とし、近傍の étale 性は基底変更により得る。 -/
theorem exists_parameter {A Ω : Type u} [CommRing A] [Field Ω] [Algebra A Ω]
    {B : Scheme.{u}} (t : B ⟶ Spec (.of A)) (x : Spec (.of Ω) ⟶ B)
    (hb : Spec.map (ofHom (algebraMap A Ω)) = x ≫ t)
    (D : Type u) [CommRing D] [Algebra A D] [Algebra.Etale A D] (f : D →ₐ[A] Ω) :
    ∃ (U : B.Etale) (y : (lifts x).obj U) (r : (overBase U).left ⟶ Spec (.of D)),
      r ≫ Spec.map (ofHom (algebraMap A D)) = (overBase U).hom ≫ t ∧
        arrow x y ≫ r = Spec.map (ofHom f.toRingHom) := by
  let a := ofHom (algebraMap A D)
  have ha : a.hom.Etale := RingHom.etale_algebraMap.mpr ‹_›
  letI : Etale (Spec.map a) := HasRingHomProperty.Spec_iff.mpr ha
  have he : a ≫ ofHom f.toRingHom = ofHom (algebraMap A Ω) :=
    CommRingCat.hom_ext f.comp_algebraMap
  have hc : x ≫ t = Spec.map (ofHom f.toRingHom) ≫ Spec.map a := by
    rw [← Spec.map_comp, he, hb]
  let U : B.Etale := MorphismProperty.Over.mk ⊤ (pullback.fst t (Spec.map a))
    (inferInstanceAs (Etale (pullback.fst t (Spec.map a))))
  let y := liftTo x U (pullback.lift x (Spec.map (ofHom f.toRingHom)) hc)
    (pullback.lift_fst _ _ _)
  exact ⟨U, y, pullback.snd t (Spec.map a), pullback.condition.symm, pullback.lift_snd _ _ _⟩

end SHIGURE.SmallEtale
