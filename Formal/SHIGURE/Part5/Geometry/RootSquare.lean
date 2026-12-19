import Formal.SHIGURE.Part5.Geometry.RootPolynomial
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# 補題D.1・D.6　根スキームのアフィン基底変更

## Implementation notes

基底変更後の環を `AdjoinRoot (P.map b)` で表示する。テンソル積の表示に移すと、
幾何点で根を読むたびに生成元を同定する必要がある。この表示では `AdjoinRoot.map_root`
がその同定を与える。普遍性は異なる宇宙の環準同型で証明し、`CommRingCat` と
`Spec` に渡すときだけ対象を同じ宇宙に取る。
-/

open Polynomial CategoryTheory CategoryTheory.Limits CommRingCat AlgebraicGeometry

namespace SHIGURE.FiniteRoot

universe u uB uT

/-- 補題D.6 の基底変更を支える根代数の普遍性。任意の係数変更と、元の係数上で
一致する二つの環準同型を取る。一致条件は余錐の条件であり、モニック性は不要。 -/
theorem existsUnique_lift_map {A : Type u} {B : Type uB} {T : Type uT}
    [CommRing A] [CommRing B] [CommRing T]
    (P : A[X]) (b : A →+* B) (u : AdjoinRoot P →+* T) (v : B →+* T)
    (h : u.comp (AdjoinRoot.of P) = v.comp b) :
    ∃! w : AdjoinRoot (P.map b) →+* T,
      w.comp (AdjoinRoot.map b P (P.map b) dvd_rfl) = u ∧
      w.comp (AdjoinRoot.of (P.map b)) = v := by
  have hz : (P.map b).eval₂ v (u (AdjoinRoot.root P)) = 0 := by
    rw [eval₂_map, ← h, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  refine ⟨AdjoinRoot.lift v _ hz, ⟨?_, AdjoinRoot.lift_comp_of hz⟩, ?_⟩
  · apply AdjoinRoot.ringHom_ext
    · rw [h]
      ext x
      simp
    · rw [RingHom.comp_apply, AdjoinRoot.map_root, AdjoinRoot.lift_root]
  · rintro w ⟨hu, hv⟩
    apply AdjoinRoot.ringHom_ext
    · rw [hv, AdjoinRoot.lift_comp_of]
    · rw [AdjoinRoot.lift_root, ← hu, RingHom.comp_apply, AdjoinRoot.map_root]

variable {A B : Type u} [CommRing A] [CommRing B]

/-- 補題D.1・D.6 の任意のアフィン基底変更に伴う座標環の押し出し。
係数環と係数変更は本文の入力で、余錐の分解は `existsUnique_lift_map` から得る。 -/
theorem isPushout_map (P : A[X]) (b : A →+* B) :
    IsPushout (ofHom (AdjoinRoot.of P)) (ofHom b)
      (ofHom (AdjoinRoot.map b P (P.map b) dvd_rfl)) (ofHom (AdjoinRoot.of (P.map b))) where
  w := by
    apply CommRingCat.hom_ext
    exact RingHom.ext (AdjoinRoot.map_of b P (P.map b) dvd_rfl)
  isColimit' := by
    refine ⟨PushoutCocone.isColimitAux' _ fun s => Classical.choice ?_⟩
    obtain ⟨w, ⟨hu, hv⟩, uniq⟩ := existsUnique_lift_map P b s.inl.hom s.inr.hom
      (congrArg CommRingCat.Hom.hom s.condition)
    refine ⟨⟨ofHom w, CommRingCat.hom_ext hu, CommRingCat.hom_ext hv, ?_⟩⟩
    intro m h₁ h₂
    exact CommRingCat.hom_ext (uniq m.hom
      ⟨congrArg CommRingCat.Hom.hom h₁, congrArg CommRingCat.Hom.hom h₂⟩)

/-- 補題D.1・D.6 のアフィン表示。任意の環準同型に沿う根スキームの引き戻しを
係数変更した多項式の根スキームで与える。分裂族には `split_map` を適用できる。 -/
theorem isPullback_spec_map (P : A[X]) (b : A →+* B) :
    IsPullback (Spec.map (ofHom (AdjoinRoot.map b P (P.map b) dvd_rfl)))
      (Spec.map (ofHom (AdjoinRoot.of (P.map b))))
      (Spec.map (ofHom (AdjoinRoot.of P))) (Spec.map (ofHom b)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_map P b)

end SHIGURE.FiniteRoot
