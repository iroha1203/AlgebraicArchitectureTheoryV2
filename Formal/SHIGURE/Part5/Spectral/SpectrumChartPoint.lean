import Formal.SHIGURE.Part5.Geometry.RootTransition
import Formal.SHIGURE.Part5.Geometry.EtaleRootChange

/-!
# 補題D.6・定理D.8　係数表示の変更と各根での茎の評価

## Implementation notes

`rootStalk_change` は変更後の茎も元の係数環からの引き戻しで計算する。
構成D.7 では変更後の実現から改めて多項式を作るため、二つの係数表示を比較する。
幾何点で一致する二つの多項式の間の整除を使うと、根代数の型を等式で移送せずに、
幾何ファイバーの両射影と各根における評価の核を比較できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.RootFamily

variable {A A' Ω : Type u} [CommRing A] [CommRing A'] [Field Ω]
  {B B' : Scheme.{u}} {t : B ⟶ Spec (.of A)} {t' : B' ⟶ Spec (.of A')}
  {P : A[X]} {P' : A'[X]} (b : A →+* A') (g : B' ⟶ B)
  (w : t' ≫ Spec.map (ofHom b) = g ≫ t) (m : P.map b = P')
  (x : Spec (.of Ω) ⟶ B') {c : A' →+* Ω} (hc : Spec.map (ofHom c) = x ≫ t')

include w hc in
/-- 補題D.6 の幾何点を基底射で送ったときの係数写像。表示の両立条件 `w` と
幾何点の表示 `hc` から、元の基底での `rootStalk` の入力を得る。 -/
theorem spec_comp_transition : Spec.map (ofHom (c.comp b)) = (x ≫ g) ≫ t := by
  rw [ofHom_comp, Spec.map_comp, hc, Category.assoc, w, Category.assoc]

/-- 補題D.6 の `rootMap` の合成を係数と根座標で比較する。幾何点での整除 `d` は
係数変更の等式 `m` と `Polynomial.map_map` から得る。 -/
private theorem inclusion_rootMap (d : P'.map c ∣ P.map (c.comp b)) :
    inclusion d ≫ rootMap P (c.comp b) =
      rootMap P' c ≫ Spec.map (ofHom (AdjoinRoot.map b P P' m.symm.dvd)) := by
  rw [inclusion, ← Spec.map_comp, ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp]
  congr 2
  ext <;> simp only [RingHom.comp_apply, restrict_of, restrict_root,
    AdjoinRoot.map_of, AdjoinRoot.map_root]

/-- 定理D.8 の係数変更後の幾何ファイバーの二つの表示を比較する。
`transition_model` が与える第二射影と、体への第一射影を用いる。 -/
private theorem rootFiberIso_transition (d : P'.map c ∣ P.map (c.comp b)) :
    (rootFiberIso (square t' P') x hc).hom ≫ inclusion d =
      (rootFiberIso ((transition_isPullback b g w m).paste_horiz (square t P)) x
        ((spec_comp_transition b g w x hc).trans (Category.assoc _ _ _))).hom := by
  have sq : IsPullback (projection (P.map (c.comp b))) (rootMap P (c.comp b))
      (Spec.map (ofHom (c.comp b))) (projection P) := (isPullback_spec_map P (c.comp b)).flip
  apply sq.hom_ext
  · rw [Category.assoc, inclusion_projection, rootFiberIso_fst, rootFiberIso_fst]
  · rw [Category.assoc, inclusion_rootMap b m d, ← Category.assoc, rootFiberIso_snd,
      Category.assoc, rootFiberIso_snd, transition_model]

variable [IsAlgClosed Ω] (hP : P.Monic)

/-- 補題D.6 の各根の点は同じ値での評価の核である。モニック性と代数閉性で
`fiberPointsEquiv` を用い、幾何点での根座標の一致 `ha` から点の像を計算する。 -/
private theorem fiberPointsEquiv_transition (hP' : P'.Monic)
    (d : P'.map c ∣ P.map (c.comp b)) (a : values P (c.comp b)) (a' : values P' c)
    (ha : a.val = a'.val) :
    PrimeSpectrum.comap (FiniteRoot.restrict d) (fiberPointsEquiv hP' c a') =
      fiberPointsEquiv hP (c.comp b) a := by
  apply PrimeSpectrum.ext
  rw [PrimeSpectrum.comap_asIdeal, fiberPointsEquiv_asIdeal, fiberPointsEquiv_asIdeal,
    RingHom.comap_ker]
  congr 1
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, restrict_comp_of, AdjoinRoot.lift_comp_of, AdjoinRoot.lift_comp_of]
  · rw [RingHom.comp_apply, restrict_root, AdjoinRoot.lift_root, AdjoinRoot.lift_root, ha]

attribute [local instance] hasSheafifyModule

/-- 補題D.6・定理D.8 の任意の基底変更と係数表示の変更における茎の評価の可換性。
モニック性、幾何点と診断係数環は補題D.6 に従う。`w` と `m` は係数表示と多項式の
引き戻し条件、`hc` は幾何点の係数表示。両側で同じ根を読む条件 `ha` は
`values_map` による根集合の同定で満たされる。 -/
theorem rootStalk_transition (Λ : Type u) [Ring Λ]
    (s : stalk (x ≫ g) (direct (display t P) Λ).val)
    (a : values P (c.comp b)) (a' : values P' c) (ha : a.val = a'.val) :
    rootStalk (square t' P') x hc (m ▸ hP.map b) Λ
      (((inverseFiberIso g x).hom.app (direct (display t P) Λ) ≫
        (SmallEtale.point x).sheafFiber.map
          (rootChange (square t P) (transition_isPullback b g w m) hP Λ).hom) s) a' =
      rootStalk (square t P) (x ≫ g) (spec_comp_transition b g w x hc) hP Λ s a := by
  rw [← rootStalk_change (square t P) (transition_isPullback b g w m) hP Λ x
    (spec_comp_transition b g w x hc), rootStalk_apply, rootStalk_apply,
    rootSections_apply, rootSections_apply]
  have d : P'.map c ∣ P.map (c.comp b) := by rw [← Polynomial.map_map, m]
  let e := rootFiberIso ((transition_isPullback b g w m).paste_horiz (square t P)) x
    ((spec_comp_transition b g w x hc).trans (Category.assoc _ _ _))
  have he : (rootFiberIso (square t' P') x hc).inv = inclusion d ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (Iso.inv_comp_eq _).mpr (rootFiberIso_transition b g w m x hc d).symm
  rw [he, ← fiberPointsEquiv_transition b hP (m ▸ hP.map b) d a a' ha]
  rfl

end SHIGURE.Diagnostic.RootFamily
