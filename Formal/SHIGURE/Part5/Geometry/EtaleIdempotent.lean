import Formal.SHIGURE.Part5.Geometry.RootLocal
import Formal.SHIGURE.Part5.Geometry.EtaleStrict

/-!
# 補題D.1・D.6　厳密局所環上の根代数の冪等元

## Implementation notes

近傍上の多項式の係数を芽に移す射と、指定した点で評価する射を明示する。
剰余体と幾何点の体を同一視すると一般の幾何点を扱えないため、
厳密局所環から幾何点の体への評価 `toField` の核と、指定した点を保つ近傍の細分を使う。
-/

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ B) {U : B.Etale} (y : (lifts x).obj U)

/-- 補題D.6 の根代数の係数変更に使う整除条件。
補題D.1 の近傍の関数の芽を評価すると、元の点での値を得る。 -/
theorem toField_map_dvd (P : Polynomial (functions U)) :
    P.map (evaluate x y) ∣ (P.map (sectionGerm x y)).map (toField x) := by
  rw [Polynomial.map_map, show (toField x).comp (sectionGerm x y) = evaluate x y from
    RingHom.ext (toField_sectionGerm x y)]

/-- 補題D.6 の冪等元の一意持ち上げ。補題D.1 の幾何点には分離閉性で十分である。
指定した étale 近傍上のモニック多項式と、幾何ファイバーの根代数の冪等元を取る。
モニック性から有限自由性を得て、解を表す étale 代数を近傍の細分に用いる。 -/
theorem existsUnique_root_lift {P : Polynomial (functions U)} (h : P.Monic)
    (e : AdjoinRoot (P.map (evaluate x y))) (he : IsIdempotentElem e) :
    ∃! z : AdjoinRoot (P.map (sectionGerm x y)), IsIdempotentElem z ∧
      AdjoinRoot.map (toField x) _ _ (toField_map_dvd x y P) z = e := by
  letI := (sectionGerm x y).toAlgebra
  letI := (evaluate x y).toAlgebra
  let g : strictRing x →ₐ[functions U] Ω :=
    { toField x with commutes' := toField_sectionGerm x y }
  refine FiniteRoot.existsUnique_root_lift h g (ker_toField x) ?_ e he
  intro D _ _ _ p
  obtain ⟨V, f, z, k, hz, hk, hp⟩ := exists_refinement x y D p.toRingHom p.comp_algebraMap
  refine ⟨{ (sectionGerm x z).comp k with commutes' := ?_ }, ?_⟩
  · intro a
    change sectionGerm x z ((k.comp (algebraMap (functions U) D)) a) = sectionGerm x y a
    rw [hk, sectionGerm_res, hz]
  · ext1 d
    change toField x (sectionGerm x z (k d)) = p d
    rw [toField_sectionGerm, ← RingHom.comp_apply, hp]
    rfl

end SHIGURE.SmallEtale
