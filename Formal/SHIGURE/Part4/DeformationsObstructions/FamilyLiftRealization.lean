import Formal.SHIGURE.Part2.Marked.ChartRingRepresentation
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction

/-!
# Lifts on the marked affine charts of Theorem 6.5

## Implementation notes

Setting 12.1 fixes the generating columns used as a basis. Equality after
`normalizedMap` retains that choice. Passing to isomorphism classes of
unmarked structures would lose the marking equations. The tensor comparison
below recovers the original realization together with all its named vectors.
-/

noncomputable section
namespace SHIGURE.FamilyLift

open CategoryTheory RealizationFamilies RealizationFamilies.Marked TensorRealization
open scoped TensorProduct

universe u
variable {k B R C : Type u} [CommRing k] [CommRing B] [CommRing R] [CommRing C]
  [Algebra k B] [Algebra k R] [Algebra k C]
  {sig : Signature.{u}} {generators rank : sig.SortType → ℕ}
  (I : ChartIndex (sig := sig) generators rank) (P : AffineLawPresentation k sig)
  (π : B →ₐ[k] R) (D : NormalizedMarkedFreeRealization (R := R) k I P)

/-- Theorem 12.2 on the chart of Construction 6.4. Evaluation and extraction
restrict to inverse maps on the two fibers for every coefficient map. -/
def realLifts :
    Points π (chartPointEquiv k I P) D ≃ Solutions (normalizedMap k I P π) D :=
  compare π (chartPointEquiv k I P) (chartPointEquiv k I P)
    (normalizedMap k I P π) (chartPointEquiv_natural k I P π) D

/-- Inverse evaluation in Theorem 12.2 reads the actual operation, quantity
and unselected marking entries of any lift in the given basis. -/
theorem realLifts_symm_coordinates (x : Solutions (normalizedMap k I P π) D) :
    assignmentOfChartHom k I P ((realLifts I P π D).symm x).val =
      x.val.val.coordinates I :=
  assignmentOfChartHom_chartHomOfRealization k I P x.val

/-- The reduction equation of Setting 12.1 holds for each coefficient
extracted from the lifted multilinear operations and marking maps. -/
theorem realLifts_reduce (x : Solutions (normalizedMap k I P π) D) (z : ChartVariable I) :
    π (x.val.val.coordinates I z) = D.val.coordinates I z := by
  rw [← realLifts_symm_coordinates I P π D x,
    ← assignmentOfChartHom_chartHomOfRealization k I P D]
  exact AlgHom.congr_fun ((realLifts I P π D).symm x).property (chartGenerator rank I P z)

/-- The coefficient triangle over the fixed reduction in Setting 12.1
sends a marked lift to the scalar extension of its actual realization. -/
theorem realNatural (π' : C →ₐ[k] R) (g : B →ₐ[k] C) (hg : π'.comp g = π)
    (f : Points π (chartPointEquiv k I P) D) :
    (realLifts I P π' D (mapPoint π π' g hg (chartPointEquiv k I P) D f)).val =
      normalizedMap k I P g (realLifts I P π D f).val :=
  chartPointEquiv_natural k I P g f.val

/-- For a square-zero extension as in Setting 12.1, the specified class
of (12.1) detects lifts satisfying all original tensor and polynomial Laws. -/
theorem realZero (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥) :
    obstruction π (chartPointEquiv k I P) D hp = 0 ↔
      Nonempty (Solutions (normalizedMap k I P π) D) :=
  zero_iff π (chartPointEquiv k I P) (chartPointEquiv k I P)
    (normalizedMap k I P π) (chartPointEquiv_natural k I P π) D hp h

/-- Theorem 12.2 recovers the given realization by tensor extension along
the reduction. The comparison respects every marking vector, including
all the columns selected as the basis in Construction 6.4. -/
theorem realTensor (x : Solutions (normalizedMap k I P π) D) :
    letI : Algebra B R := π.toRingHom.toAlgebra
    ∃ e : extendStructure B R x.val.val.realization ≅ D.val.realization,
      ∀ (s : sig.SortType) (v : Fin (generators s) → B),
        e.hom.onSort s ((1 : R) ⊗ₜ[B] x.val.val.marking s v) =
          D.val.marking s (fun j => π (v j)) := by
  have comparison := normalizedMap_tensorComparison k I P π x.val
  rw [x.property] at comparison
  exact comparison

end SHIGURE.FamilyLift
