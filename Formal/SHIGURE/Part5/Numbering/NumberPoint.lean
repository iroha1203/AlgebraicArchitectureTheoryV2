import Formal.SHIGURE.Part5.Numbering.NumberFiber
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# 命題D.9・定理16.32　有限射の幾何ファイバー

## Implementation notes

基点の上への引き戻しは有限離散で、すべての点が閉じている。代数閉体上の閉点との
対応により、射として定めた根をすべて回収する。ここでは étale 性は不要。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U) (q : R ⟶ U) [IsFinite q]

omit [IsAlgClosed Ω] in
/-- 命題D.9 の代数閉体値点のファイバーの有限性。体上の有限射の性質だけで従う。 -/
theorem finite_pullback : Finite (pullback x q).carrier := by
  have h := (pullback.fst x q).finite_preimage_singleton (IsLocalRing.closedPoint Ω)
  rw [show ({IsLocalRing.closedPoint Ω} : Set (PrimeSpectrum Ω)) = Set.univ from
    Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _), Set.preimage_univ] at h
  exact Set.finite_univ_iff.mp h

omit [IsAlgClosed Ω] in
/-- 命題D.9 の有限なファイバーの離散性。基点の係数体の代数閉性は不要。 -/
theorem discrete_pullback : DiscreteTopology (pullback x q).carrier := by
  have h := (pullback.fst x q).isDiscrete_preimage_singleton (IsLocalRing.closedPoint Ω)
  rw [show ({IsLocalRing.closedPoint Ω} : Set (PrimeSpectrum Ω)) = Set.univ from
    Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _), Set.preimage_univ] at h
  exact isDiscrete_univ_iff.mp h

/-- 命題D.9 の有限射の幾何ファイバーと引き戻しの台空間との対応。 -/
def points : Fiber x q ≃ (pullback x q).carrier :=
  letI := discrete_pullback x q
  (fiberEquiv x q).trans ((pointEquivClosedPoint (pullback.fst x q)).trans
    (Equiv.subtypeUnivEquiv fun _ => isClosed_singleton))

/-- 命題D.9 の同定した点の第二射影は元の根が定める点。 -/
theorem points_snd (y : Fiber x q) :
    pullback.snd x q (points x q y) = y.val (IsLocalRing.closedPoint Ω) :=
  congrArg (fun g : Spec (.of Ω) ⟶ R => g (IsLocalRing.closedPoint Ω)) (fiberEquiv_snd x q y)

/-- 命題D.9 で幾何ファイバーの有限性から番号付けに使う有限集合を得る。 -/
theorem finite_fiber : Finite (Fiber x q) :=
  letI := finite_pullback x q
  Finite.of_injective _ (points x q).injective

end SHIGURE.Diagnostic.Numbering
