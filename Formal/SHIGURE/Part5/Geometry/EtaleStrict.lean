import Formal.SHIGURE.Part5.Geometry.EtalePolynomial
import Formal.SHIGURE.Part5.Geometry.EtaleSimpleRoot
import Formal.SHIGURE.Part5.Geometry.EtaleRefine
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# 補題D.1　単根の持ち上げと剰余体の分離閉性

## Implementation notes

指定された根で導関数が消えないことを使って、その導関数を可逆にした標準エタール代数へ移る。既約多項式のすべての根に番号を振らずに、選んだ単根だけを保って細分できる。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

open Polynomial
variable [IsSepClosed Ω]

/-- 補題D.1 の近傍の関数を係数とするモニック方程式の単根は、
導関数を可逆にしたエタール近傍の関数として持ち上がる。 -/
theorem lift_simple {U : B.Etale} (y : (lifts x).obj U)
    (p : Polynomial (functions U)) (hp : p.Monic) (a : Ω)
    (ha : p.eval₂ (evaluate x y) a = 0) (hd : p.derivative.eval₂ (evaluate x y) a ≠ 0) :
    ∃ r : strictRing x, p.eval₂ (sectionGerm x y) r = 0 ∧ toField x r = a := by
  let D : StandardEtalePair (functions U) :=
    ⟨p, hp, p.derivative, 1, 0, 1, by simp⟩
  letI := (evaluate x y).toAlgebra
  have h : D.HasMap a := ⟨ha,isUnit_iff_ne_zero.mpr hd⟩
  obtain ⟨V,f,z,k,e,hk,hj⟩ := exists_refinement x y D.Ring (D.lift a h).toRingHom
    (D.lift a h).comp_algebraMap
  have ev : p.eval₂ (algebraMap (functions U) D.Ring) D.X = 0 := D.hasMap_X.1
  refine ⟨sectionGerm x z (k D.X), ?_, ?_⟩
  · have eq : (sectionGerm x z).comp (res f) = sectionGerm x y := by
      ext1 s
      rw [RingHom.comp_apply, sectionGerm_res, e]
    have t := congrArg (sectionGerm x z) (congrArg k ev)
    rwa [hom_eval₂, hk, hom_eval₂, eq, map_zero, map_zero] at t
  · rw [toField_sectionGerm, ← RingHom.comp_apply, hj]
    exact D.lift_X a h

/-- 補題D.1 の近傍の余極限は、指定した幾何点の体における単根を持ち上げる。 -/
theorem strict_simple (P : Polynomial (strictRing x)) (hP : P.Monic) (a : Ω)
    (ha : P.eval₂ (toField x) a = 0) (hd : P.derivative.eval₂ (toField x) a ≠ 0) :
    ∃ r : strictRing x, P.eval r = 0 ∧ toField x r = a := by
  obtain ⟨U,y,p,hp,rfl⟩ := exists_monic x P hP
  have e : (toField x).comp (sectionGerm x y) = evaluate x y :=
    RingHom.ext (toField_sectionGerm x y)
  rw [eval₂_map, e] at ha
  rw [derivative_map, eval₂_map, e] at hd
  simpa only [eval_map] using lift_simple x y p hp a ha hd

/-- 補題D.1 の厳密局所環の剰余体は分離閉である。 -/
theorem residue_isSepClosed : IsSepClosed (IsLocalRing.ResidueField (strictRing x)) :=
  isSepClosed_residueField_of_simpleRoot (toField x) (ker_toField x) (strict_simple x)

end SHIGURE.SmallEtale
