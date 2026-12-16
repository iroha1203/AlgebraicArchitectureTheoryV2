import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveTransport

/-! # Single comparisons for charts and overlaps of Theorem 10.6

## Implementation notes

Use the chart equivalences only at the remaining chart indices.
On overlaps we recover morphisms directly. There is no requirement
that arbitrary transitions without the cocycle descend.
-/

noncomputable section
namespace SHIGURE.Transition.Family
open CategoryTheory
universe w u v u' v' a b
variable {I : Type w} {C : I → Type u} {D : I → Type u'}
  [∀ i, Category.{v} (C i)] [∀ i, Category.{v'} (D i)]
  (p q : ∀ i, C i ⥤ D i)
  {A : I → Type a} [∀ i, Category.{b} (A i)]

/-- Simultaneous comparison on the residual overlaps. -/
def overlap (R : ∀ i, A i ⥤ Data (p i) (q i)) : (∀ i, A i) ⥤ Raw p q :=
  Functor.pi R ⋙ bundle p q

/-- Restrict every component map on the overlaps. -/
theorem overlap_map (R : ∀ i, A i ⥤ Data (p i) (q i))
    {X Y : ∀ i, A i} (f : X ⟶ Y) (i : I) :
    ((overlap p q R).map f).app i = ((R i).map (f i)).app := rfl

/-- An overlap comparison is sufficient on hom sets. -/
theorem overlap_fullyFaithful (R : ∀ i, A i ⥤ Data (p i) (q i))
    (h : ∀ i, (R i).Full ∧ (R i).Faithful) :
    (overlap p q R).Full ∧ (overlap p q R).Faithful := by
  obtain ⟨full, faithful⟩ := pi_fullyFaithful R (fun i => (h i).1) (fun i => (h i).2)
  letI := bundle_isEquivalence p q
  unfold overlap
  exact ⟨inferInstance, inferInstance⟩

variable (P : ∀ i, ObjectProperty (Data (p i) (q i)))
  (R : ∀ i, A i ⥤ (P i).FullSubcategory)

/-- Restrict simultaneously on all residual charts. -/
def chart : (∀ i, A i) ⥤ (valid p q P).FullSubcategory :=
  Functor.pi R ⋙ checked p q P

/-- The local object and every transition are those of the given comparison. -/
theorem chart_at (X : ∀ i, A i) (i : I) :
    (atIndex p q i).obj ((chart p q P R).obj X).obj = ((R i).obj (X i)).obj := rfl

/-- The induced square is the given local square. -/
theorem chart_map {X Y : ∀ i, A i} (f : X ⟶ Y) (i : I) :
    ((chart p q P R).map f).hom.app i = ((R i).map (f i)).hom.app := rfl

/-- Effectiveness and all maps simultaneously at the remaining indices. -/
theorem chart_isEquivalence (h : ∀ i, (R i).IsEquivalence) :
    (chart p q P R).IsEquivalence := by
  letI := checked_isEquivalence p q P
  unfold chart
  infer_instance

end SHIGURE.Transition.Family
