import Formal.SHIGURE.Part2.Marked.ChartRingRepresentation
import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderScale

/-!
# First-order deformations of marked realizations (Theorem 12.4)

## Implementation notes

The base point is an actual realization in the chart of Theorem 6.5.
Its marking and operation entries give the evaluation point of the Jacobian.
Using the fiber of `normalizedMap` over that realization keeps the chosen
basis and all named vectors in the reduction equation.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open Jet RealizationFamilies RealizationFamilies.Marked TensorRealization

universe u₂
variable {k : Type u₂} [Field k] {sig : Signature.{u₂}} {generators rank : sig.SortType → ℕ}
  (I : ChartIndex (sig := sig) generators rank) [Fintype (ChartVariable I)]
  (P : AffineLawPresentation k sig) (D : NormalizedMarkedFreeRealization (R := k) k I P)
  {J : Type*} (f : J → ChartAmbient k I)
  (hf : localIdeal (D.val.coordinates I) (Ideal.span (Set.range f)) =
    localIdeal (D.val.coordinates I) (chartLawIdeal rank I P))

/-- Theorem 12.4 on a finite marked chart. The original Laws supply vanishing
at the point, and the equations need only generate their ideal locally. -/
def marked :
    Directions (D.val.coordinates I) f ≃
      FamilyLift.Solutions (normalizedMap k I P (origin k 2 (by decide))) D := by
  let e := semantic (D.val.coordinates I) (chartLawIdeal rank I P) f
    (realization_coordinates_vanish k I P D) hf (chartPointEquiv k I P) (chartPointEquiv k I P)
    (normalizedMap k I P (origin k 2 (by decide)))
    (chartPointEquiv_natural k I P (origin k 2 (by decide)))
  refine e.trans (Equiv.subtypeEquiv (Equiv.refl _) (fun E => ?_))
  exact iff_of_eq (congrArg (fun d => normalizedMap k I P (origin k 2 (by decide)) E = d)
    ((chartPointEquiv k I P).apply_symm_apply D))

/-- Reading an independent marking or primitive entry in the given basis
recovers the corresponding dual number in the expansion of Theorem 12.4. -/
theorem marked_coordinate (v : Directions (D.val.coordinates I) f) (z : ChartVariable I) :
    (marked I P D f hf v).val.val.coordinates I z = jet (D.val.coordinates I z) (v.val z) := by
  refine (congrFun (assignmentOfChartHom_chartHomOfRealization k I P
    (marked I P D f hf v).val) z).symm.trans ?_
  exact semantic_coordinate (D.val.coordinates I) (chartLawIdeal rank I P) f
    (realization_coordinates_vanish k I P D) hf (chartPointEquiv k I P) (chartPointEquiv k I P)
    (normalizedMap k I P (origin k 2 (by decide)))
    (chartPointEquiv_natural k I P (origin k 2 (by decide))) v z

/-- Naturality in Theorem 12.4 acts on the actual realization by the
coefficient operation of the marked chart, including for zero scalar. -/
theorem marked_smul (c : k) (v : Directions (D.val.coordinates I) f) :
    (marked I P D f hf (c • v)).val =
      normalizedMap k I P (scale c) (marked I P D f hf v).val :=
  semantic_smul (D.val.coordinates I) (chartLawIdeal rank I P) f
    (realization_coordinates_vanish k I P D) hf (chartPointEquiv k I P) (chartPointEquiv k I P)
    (normalizedMap k I P (origin k 2 (by decide)))
    (chartPointEquiv_natural k I P (origin k 2 (by decide))) c
    (normalizedMap k I P (scale c)) (chartPointEquiv_natural k I P (scale c)) v

end SHIGURE.FirstOrder
