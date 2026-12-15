import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Cotangent space dimensions over the base field at a rational point (C.2) -/

namespace SHIGURE.RationalPoint

/-- Scalar restriction along a field isomorphism preserves `Module.finrank`.
In Lemma C.2, rationality supplies the isomorphism from the base field to the
residue field, and the cotangent space carries its residue field action. -/
theorem finrank_comp_equiv {k K : Type*} [Field k] [Field K] (e : k ≃+* K)
    (V : Type*) [AddCommGroup V] [Module K V] :
    letI := Module.compHom V e.toRingHom
    Module.finrank k V = Module.finrank K V := by
  letI := Module.compHom V e.toRingHom
  let b := Module.Free.chooseBasis k V
  exact (Module.finrank_eq_nat_card_basis b).trans
    (Module.finrank_eq_nat_card_basis (b.mapCoeffs e (fun _ _ => rfl))).symm

end SHIGURE.RationalPoint
