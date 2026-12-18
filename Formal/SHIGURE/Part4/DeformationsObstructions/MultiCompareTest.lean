import Formal.SHIGURE.Part4.DeformationsObstructions.MultiCompareQuotient
import Formal.SHIGURE.Part4.DeformationsObstructions.MultiPairFailure

/-! # A redundant presentation in Theorem 12.16(4) -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
namespace Test.PairPoint
open MvPolynomial Algebra
variable (k : Type) [CommRing k]

/-- Adjoin an additional generator with value zero. -/
def redundant : Generators k (First k) (Option (Fin 2)) :=
  Generators.ofSurjective (fun i => i.elim 0 (coords k).val) (by
    intro x
    obtain ⟨p,rfl⟩ := (coords k).aeval_val_surjective x
    refine ⟨rename some p,?_⟩
    rw [aeval_rename]
    rfl)

/-- A nonzero obstruction survives the change of generator set. -/
theorem still_nonzero [Nontrivial k] :
    ∃ a b : Tangent (redundant k), mixed (redundant k) a b ≠ 0 := by
  let u : Tangent (coords k) := ⟨_,(directions k).1⟩
  let v : Tangent (coords k) := ⟨_,(directions k).2⟩
  obtain ⟨a,ha,_⟩ := direction_unique (redundant k) _ (direction_base (coords k) u)
  obtain ⟨b,hb,_⟩ := direction_unique (redundant k) _ (direction_base (coords k) v)
  refine ⟨a,b,?_⟩
  rw [← compare_mixed (coords k) (redundant k) u v a b ha.symm hb.symm,
    ne_eq,map_eq_zero_iff _ (Based.compare _ _).injective]
  exact nonzero k

end Test.PairPoint

end SHIGURE.Mixed
