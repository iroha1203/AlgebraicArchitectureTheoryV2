import Formal.SHIGURE.Part7.ChangePathsCosts.CostEquivalence
import Mathlib.CategoryTheory.Sigma.Basic

/-! # Proposition E.7 for the complete families and distances of E.1

## Implementation notes

The ambient groupoid is the disjoint union over all finite lengths. Each summand
retains the two specified endpoint identifications and all comparisons between
paths passing the given conditions. A comparison of whole families may change
the length. The auxiliary construction by summands is used for primitive
renamings, which keep every original time index.
-/

namespace SHIGURE.PathCostComparison

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.AdmissiblePathsCosts

open scoped ENNReal

universe u v w z c ch d dh e eh p ph

noncomputable section

namespace ByLength

variable {X : ℕ → Type u} [∀ i, Category.{v} (X i)]
    {Y : ℕ → Type w} [∀ i, Category.{z} (Y i)]

/-- Combine the functors at all lengths without identifying any two steps. -/
def map (F : ∀ i, X i ⥤ Y i) : (Σ i, X i) ⥤ Σ i, Y i :=
  CategoryTheory.Sigma.desc fun i => F i ⋙ CategoryTheory.Sigma.incl i

/-- The disjoint union preserves the equivalences and their unit and counit.
The two families may live in different object and morphism universes. -/
def equivalence (F : ∀ i, X i ≌ Y i) : (Σ i, X i) ≌ Σ i, Y i :=
  CategoryTheory.Equivalence.mk (map fun i => (F i).functor) (map fun i => (F i).inverse)
    (NatIso.ofComponents
      (fun ⟨i, x⟩ => (CategoryTheory.Sigma.incl (C := X) i).mapIso ((F i).unitIso.app x))
      (by
        rintro ⟨i, x⟩ ⟨_, y⟩ ⟨f⟩
        exact congrArg CategoryTheory.Sigma.SigmaHom.mk ((F i).unitIso.hom.naturality f)))
    (NatIso.ofComponents
      (fun ⟨i, y⟩ => (CategoryTheory.Sigma.incl (C := Y) i).mapIso ((F i).counitIso.app y))
      (by
        rintro ⟨i, x⟩ ⟨_, y⟩ ⟨f⟩
        exact congrArg CategoryTheory.Sigma.SigmaHom.mk ((F i).counitIso.hom.naturality f)))

/-- The forward comparison preserves the original length tag and each object. -/
theorem equivalence_obj (F : ∀ i, X i ≌ Y i) (i : ℕ) (x : X i) :
    (equivalence F).functor.obj ⟨i, x⟩ = ⟨i, (F i).functor.obj x⟩ := rfl

end ByLength

section Family

variable {C : Type c} [Category.{ch} C] {E : Type e} [Groupoid.{eh} E]
    (F : E ⥤ ChangeGroupoid C) (a b : C) (allowed : Conditions F a b)

/-- All passing paths at one length, with the original morphisms of §8.4. -/
abbrev Accepted (n : ℕ) :=
  ObjectProperty.FullSubcategory (fun x : Between F a b n => x ∈ allowed n)

/-- All passing paths at all finite lengths, still carrying the original length tag. -/
abbrev Family := Σ n, Accepted F a b allowed n

/-- The inverse of a comparison in the disjoint union inverts it at its own length. -/
instance familyGroupoid : Groupoid (Family F a b allowed) where
  toCategory := CategoryTheory.Sigma.sigma
  inv := by
    rintro ⟨i, x⟩ ⟨_, y⟩ ⟨f⟩
    exact CategoryTheory.Sigma.SigmaHom.mk (Groupoid.inv f)
  inv_comp := by
    rintro ⟨i, x⟩ ⟨_, y⟩ ⟨f⟩
    exact congrArg CategoryTheory.Sigma.SigmaHom.mk (Groupoid.inv_comp f)
  comp_inv := by
    rintro ⟨i, x⟩ ⟨_, y⟩ ⟨f⟩
    exact congrArg CategoryTheory.Sigma.SigmaHom.mk (Groupoid.comp_inv f)

/-- The E.1 cost on a single length summand, invariant by the actual step comparisons. -/
def feeAt (c : StepCost E) (n : ℕ) : StepCost (Accepted F a b allowed n) :=
  ofInvariant (fun x => pathCost c x.obj.fst)
    (fun _ _ i => pathCost_fixed_comparison c i.hom.hom)

/-- The charge on every path in the disjoint union. -/
def total (c : StepCost E) : StepCost (Family F a b allowed) :=
  CategoryTheory.Sigma.desc (feeAt F a b allowed c)

/-- Reading the total fee at any length recovers the original E.1 sum. -/
theorem total_obj (c : StepCost E) (x : Family F a b allowed) :
    ((total F a b allowed c).obj x).as = pathCost c x.2.obj.fst := rfl

/-- The attained values across all length summands are exactly the values of E.1. -/
theorem values_total (c : StepCost E) :
    values (total F a b allowed c) = costs c F a b allowed := by
  ext r
  constructor
  · rintro ⟨⟨n, x⟩, rfl⟩
    exact ⟨n, x.obj, x.property, rfl⟩
  · rintro ⟨n, x, hx, rfl⟩
    exact ⟨⟨n, x, hx⟩, rfl⟩

/-- The full subcategory of paths attaining the actual E.1 distance. -/
theorem minimum_total_iff (c : StepCost E) (x : Family F a b allowed) :
    minimum (total F a b allowed c) x ↔ pathCost c x.2.obj.fst = distance c F a b allowed := by
  rw [minimum_iff_eq_sInf, total_obj, values_total, distance_eq_sInf]

/-- If the distance is not attained, the minimizing groupoid really is empty. -/
theorem empty_minimum_iff (c : StepCost E) :
    IsEmpty (minimum (total F a b allowed c)).FullSubcategory ↔
      distance c F a b allowed ∉ costs c F a b allowed := by
  rw [← not_nonempty_iff, minimum_nonempty_iff, values_total, distance_eq_sInf]

/-- In particular E.1's parallel arrows have no minimizing object. -/
theorem parallel_no_minimum :
    IsEmpty (minimum (total Parallel.rules Unit ℕ (fun _ => Set.univ)
      Parallel.fee)).FullSubcategory :=
  (empty_minimum_iff _ _ _ _ _).mpr Parallel.not_attained

variable {D : Type d} [Category.{dh} D] {P : Type p} [Groupoid.{ph} P]
    (H : P ⥤ ChangeGroupoid D) (a' b' : D) (other : Conditions H a' b')
    (c : StepCost E) (d : StepCost P)
    (A : Family F a b allowed ≌ Family H a' b' other)
    (preserve : ∀ x, pathCost d (A.functor.obj x).2.obj.fst = pathCost c x.2.obj.fst)

include preserve

/-- Proposition E.7 for the original paths of E.1, with arbitrary evaluation
conditions and no prior bound on the path lengths. -/
theorem paths_costs_eq : costs c F a b allowed = costs d H a' b' other := by
  rw [← values_total, ← values_total]
  exact values_eq _ _ A preserve

/-- The actual E.1 distances agree, including if neither infimum is attained. -/
theorem paths_distance_eq : distance c F a b allowed = distance d H a' b' other :=
  congrArg sInf (paths_costs_eq F a b allowed H a' b' other c d A preserve)

/-- The equivalence on the full minimizing path groupoids restricts the given
comparison and its quasi-inverse. -/
def optimalPaths :
    (minimum (total F a b allowed c)).FullSubcategory ≌
      (minimum (total H a' b' other d)).FullSubcategory :=
  minimumEquivalence _ _ A preserve

end Family

end

end SHIGURE.PathCostComparison
