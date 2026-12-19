import Formal.SHIGURE.Part5.Geometry.RootKernel
import Formal.SHIGURE.Part5.Geometry.RootJacobian
import Formal.SHIGURE.Part5.Geometry.RootLift

/-!
# 補題D.1・D.6　局所環への冪等元の一意持ち上げ

## Implementation notes

一つのエタール近傍上で解が得られることと、局所環での解の一意性を区別する。
近傍から局所環への係数射を与えれば、剰余代数上の解を一意に持ち上げられる。
幾何点での評価にも適用するため、剰余体からさらに拡張する場合を許し、全射性は課さない。
-/

open Polynomial
noncomputable section
namespace SHIGURE.FiniteRoot

universe u
variable {A : Type u} [CommRing A] {P : A[X]} (h : P.Monic)
  {B C : Type*} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
  [IsLocalRing B] (g : B →ₐ[A] C) (hg : RingHom.ker g.toRingHom = IsLocalRing.maximalIdeal B)

include h hg in
/-- 補題D.6 の局所環上の有限根代数において、同じ剰余像を持つ冪等元は一致する。
係数写像の核が極大イデアルであることを使い、根代数での合同を得る。 -/
theorem unique_root_lift {e f : AdjoinRoot (P.map (algebraMap A B))}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (w : AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) e =
      AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) f) : e = f := by
  letI := (finite_free (h.map (algebraMap A B))).1
  apply idempotent_eq_of_residue_eq B he hf
  rw [Ideal.Quotient.eq, ← hg, ← ker_adjoinRoot_map h g, RingHom.mem_ker, map_sub, w, sub_self]

include h hg in
/-- 補題D.6 の局所環への一意持ち上げ。エタール近傍の評価の延長条件は、
厳密局所環ではその近傍から余極限への構造射で満たされる。
有限自由根代数のモニック性からパラメータ環のエタール性を得る。 -/
theorem existsUnique_root_lift
    (extend : ∀ (D : Type u) [CommRing D] [Algebra A D] [Algebra.Etale A D] (p : D →ₐ[A] C),
      ∃ f : D →ₐ[A] B, g.comp f = p)
    (e : AdjoinRoot (P.map (algebraMap A C))) (he : IsIdempotentElem e) :
    ∃! x : AdjoinRoot (P.map (algebraMap A B)), IsIdempotentElem x ∧
      AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) x = e := by
  obtain ⟨hD, p, z, hz, hp⟩ := exists_etale_lift h e he
  letI := hD
  obtain ⟨f, rfl⟩ := extend _ p
  let m := AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f)
  have eq : AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) (m z) = e := by
    dsimp only [m]
    rw [← RingHom.comp_apply, AdjoinRoot.map_comp_map]
    exact hp
  refine ⟨m z, ⟨hz.map m, eq⟩, ?_⟩
  intro y hy
  exact unique_root_lift h g hg hy.1 (hz.map m) (hy.2.trans eq.symm)

end SHIGURE.FiniteRoot
