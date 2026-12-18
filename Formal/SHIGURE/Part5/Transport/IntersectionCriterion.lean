import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionNatural

/-!
# 第14章 §14.6　交差が係数変更と交換する条件

Implementation notes. 付録 C.10 の自然同型 `intersectionTor` と自然性
`intersectionTor_natural` を使う。交差の増分の消滅を実際の二つの部分加群の
等式に戻し、差写像から誘導された射の全射性を直接判定する。
-/

namespace SHIGURE.Intersection
open DerivedTensor

universe u
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S] (U V : Submodule R M)

/-- 交差増分の判定に用いる一般の部分商の消滅条件。 -/
private theorem portion_subsingleton_iff {A E : Type u} [CommRing A]
    [AddCommGroup E] [Module A E] (J I : Submodule A E) (h : I ≤ J) :
    Subsingleton (portion J I) ↔ I = J := by
  rw [portion, Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact ⟨fun k => le_antisymm h k, fun k => k.ge⟩

/-- 定理14.13 の左辺が零であることを周囲加群内で判定する。 -/
theorem gain_subsingleton_iff :
    Subsingleton (Gain S U V) ↔
      (U ⊓ V : Submodule R M).baseChange S = U.baseChange S ⊓ V.baseChange S :=
  portion_subsingleton_iff _ _ (baseChange_inf_le S U V)

/-- 定理14.13。自然同型 C.10 により交差の保存は Tor 上の差の全射性と同値。 -/
theorem baseChange_inf_iff_surjective :
    (U ⊓ V : Submodule R M).baseChange S = U.baseChange S ⊓ V.baseChange S ↔
      Function.Surjective (torMap (ModuleCat.of R S) (pair U V).g 1).hom := by
  rw [← gain_subsingleton_iff, (intersectionTor S U V).toEquiv.subsingleton_congr,
    TorQuot, Coker, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]

end SHIGURE.Intersection
