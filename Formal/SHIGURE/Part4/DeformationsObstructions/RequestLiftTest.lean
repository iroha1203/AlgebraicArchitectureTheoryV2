import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTest
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestExt
import Formal.SHIGURE.Part4.DeformationsObstructions.RequestTorsor

/-! # Zero and nonzero specified classes in Proposition 12.20 -/

noncomputable section
namespace SHIGURE.Request
universe u v w t r z
open MvPolynomial
namespace Test
variable (k : Type) [CommRing k]

/-- With zero demand, the specified class vanishes at the same point. -/
theorem vanishes :
    letI := (aeval (R := k) (0 : Unit → k)).toAlgebra
    letI := (demand (0 : Unit → k) 0).toAlgebra
    Cotangent.specifiedExt (CommAlgCat.of (MvPolynomial Unit k) (Ring (fixed k)))
      (scalar (fixed k) 0 0 (at_zero k)) (projection 0 0) (onto 0 0) = 0 := by
  exact (specified_zero _ _ _ _ (at_zero k)).mpr
    ((exists_iff _ _ _ _ (at_zero k)).mp (still k))

/-- The fixed equation detects the requested change in the actual Ext group. -/
theorem contrast [Nontrivial k] :
    letI := (aeval (R := k) (0 : Unit → k)).toAlgebra
    letI := (demand (0 : Unit → k) 1).toAlgebra
    Cotangent.specifiedExt (CommAlgCat.of (MvPolynomial Unit k) (Ring (fixed k)))
      (scalar (fixed k) 0 0 (at_zero k)) (projection 0 1) (onto 0 1) ≠ 0 := by
  exact fun e => blocked k ((exists_iff _ _ _ _ (at_zero k)).mpr
    ((specified_zero _ _ _ _ (at_zero k)).mp e))

/-- A nonzero kernel displacement changes the internal coordinate
while preserving the same external request. -/
theorem moves [Nontrivial k] :
    ∃ (a : LinearMap.ker (internal (fixed k) 0 0)) (x : Solutions (fixed k) 0 0 0),
      (torsor _ _ _ _ (at_zero k) (still k)).vadd a x ≠ x := by
  obtain ⟨x⟩ := still k
  have h : (1 : Unit → k) ∈ LinearMap.ker (internal (fixed k) 0 0) := by
    apply LinearMap.mem_ker.mpr
    funext i
    change (FirstOrder.row (Sum.elim (0 : Unit → k) (0 : Unit → k))
      (fixed k i) ∘ Sum.inl) ⬝ᵥ (1 : Unit → k) = _
    simp [dotProduct, FirstOrder.row_X, fixed]
  refine ⟨⟨1,h⟩,x,fun e => ?_⟩
  have q := congrArg (fun y : Solutions (fixed k) 0 0 0 => y.val ()) e
  dsimp only at q
  rw [torsor_vadd_apply] at q
  exact one_ne_zero (add_right_cancel (q.trans (zero_add _).symm))

end Test

end SHIGURE.Request
