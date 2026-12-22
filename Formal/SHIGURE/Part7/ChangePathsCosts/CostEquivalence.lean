import Formal.SHIGURE.Part7.ChangePathsCosts.AdmissiblePathsCosts
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-! # Cost-preserving comparison of path groupoids (Proposition E.7)

## Implementation notes

The two groupoids already incorporate the endpoint identifications and the
imposed conditions. As in E.1, a cost is a functor to the discrete extended
nonnegative reals. Thus every comparison used to identify a preimage preserves
the cost. No minimum, bounded length or finiteness of the family is required.

We restrict the equivalence itself to the full subcategories at the infimum.
Both sides can be empty. A predicate defined only on isomorphism classes
would discard the automorphisms of the optimal objects.
-/

namespace SHIGURE.PathCostComparison

open CategoryTheory SHIGURE.AdmissiblePathsCosts

open scoped ENNReal

universe g gh h hh

noncomputable section

variable {G : Type g} [Groupoid.{gh} G] {H : Type h} [Groupoid.{hh} H]

/-- The costs actually attained in the groupoid, including any infinite costs. -/
def values (c : StepCost G) : Set ℝ≥0∞ :=
  Set.range fun x => (c.obj x).as

/-- The objects attaining the infimum in Proposition E.7. -/
def minimum (c : StepCost G) : ObjectProperty G :=
  fun x => (c.obj x).as = sInf (values c)

namespace Examples

/-- Two choices with distinct invariant fees in the sense of E.1. -/
def bitCost : StepCost (Discrete Bool) :=
  Discrete.functor fun b => ⟨if b then 1 else 0⟩

/-- The cheaper object passes the minimum test and the costlier object fails it. -/
theorem bit_minimum :
    minimum bitCost ⟨false⟩ ∧ ¬ minimum bitCost ⟨true⟩ := by
  have h : sInf (values bitCost) = 0 :=
    le_antisymm (sInf_le (show 0 ∈ values bitCost from ⟨⟨false⟩, rfl⟩)) bot_le
  change (0 : ℝ≥0∞) = sInf (values bitCost) ∧ (1 : ℝ≥0∞) ≠ sInf (values bitCost)
  rw [h]
  exact ⟨rfl, one_ne_zero⟩

end Examples

variable (c : StepCost G)

/-- A minimum has cost equal to the infimum of the actually attained values. -/
theorem minimum_iff_eq_sInf (x : G) :
    minimum c x ↔ (c.obj x).as = sInf (values c) := Iff.rfl

/-- An actual minimizer has the least cost among all original objects. -/
theorem minimum_iff (x : G) :
    minimum c x ↔ ∀ y, (c.obj x).as ≤ (c.obj y).as := by
  constructor
  · intro h y
    exact h.le.trans (sInf_le (show (c.obj y).as ∈ values c from ⟨y, rfl⟩))
  · intro h
    refine le_antisymm (le_sInf ?_) (sInf_le (show (c.obj x).as ∈ values c from ⟨x, rfl⟩))
    rintro _ ⟨y, rfl⟩
    exact h y

/-- The full subcategory is nonempty exactly when the infimum is attained. -/
theorem minimum_nonempty_iff :
    Nonempty (minimum c).FullSubcategory ↔ sInf (values c) ∈ values c :=
  ⟨fun ⟨x⟩ => ⟨x.obj, x.property⟩, fun ⟨x, hx⟩ => ⟨⟨x, hx⟩⟩⟩

/-- The comparison law of E.1 makes the optimum invariant under all isomorphisms. -/
instance minimum_closed : (minimum c).IsClosedUnderIsomorphisms where
  of_iso e h := (comparison_cost c e.hom).symm.trans h

variable (d : StepCost H) (F : G ≌ H)
    (hcost : ∀ x, (d.obj (F.functor.obj x)).as = (c.obj x).as)

include hcost

/-- The counit recovers precisely the original cost of each target object. -/
theorem inverse_cost (y : H) :
    (c.obj (F.inverse.obj y)).as = (d.obj y).as :=
  (hcost _).symm.trans (comparison_cost d (F.counitIso.app y).hom)

/-- Proposition E.7. Both inclusions of the attained value sets follow from the
two actual functors of the equivalence. -/
theorem values_eq : values c = values d := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨F.functor.obj x, hcost x⟩
  · rintro ⟨y, rfl⟩
    exact ⟨F.inverse.obj y, inverse_cost c d F hcost y⟩

/-- Proposition E.7 covers the empty and the unattained cases as well. -/
theorem infimum_eq : sInf (values c) = sInf (values d) :=
  congrArg sInf (values_eq c d F hcost)

/-- The target minimum predicate pulls back to the original minimum predicate. -/
theorem inverseImage_minimum : (minimum d).inverseImage F.functor = minimum c := by
  funext x
  change ((d.obj (F.functor.obj x)).as = sInf (values d)) = ((c.obj x).as = sInf (values c))
  rw [hcost, infimum_eq c d F hcost]

/-- Proposition E.7. Restrict the forward functor, its inverse, the unit and the
counit to the two actual full groupoids of minimizing objects. -/
def minimumEquivalence : (minimum c).FullSubcategory ≌ (minimum d).FullSubcategory :=
  F.congrFullSubcategory (inverseImage_minimum c d F hcost)

/-- The restricted equivalence uses the same forward map on all comparison arrows. -/
theorem minimumEquivalence_map {x y : (minimum c).FullSubcategory} (f : x ⟶ y) :
    ((minimumEquivalence c d F hcost).functor.map f).hom = F.functor.map f.hom := rfl

/-- The quasi-inverse restricts the original inverse on objects. -/
theorem minimumEquivalence_inverse (y : (minimum d).FullSubcategory) :
    ((minimumEquivalence c d F hcost).inverse.obj y).obj = F.inverse.obj y.obj := rfl

end

end SHIGURE.PathCostComparison
