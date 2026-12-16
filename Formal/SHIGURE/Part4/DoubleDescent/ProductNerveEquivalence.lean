import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveData

/-! # Regrouping transitions in Theorem 10.6

## Implementation notes

The other direction indexes a family of transition categories in
Definition 10.4. Evaluating at each index recovers the original objects
and squares exactly. Choosing representatives up to isomorphism would
hide the maps used in the interchange square and require transporting
the chart tests. Here the tests are reused at the original objects.
-/

noncomputable section
namespace SHIGURE.Transition.Family
open CategoryTheory
universe w u v u' v' a b
variable {I : Type w} {C : I → Type u} {D : I → Type u'}
  [∀ i, Category.{v} (C i)] [∀ i, Category.{v'} (D i)]
  (p q : ∀ i, C i ⥤ D i)

/-- Recover the individual overlap squares of Definition 10.4 from
the single square in the product category. -/
def fullyFaithfulBundle : (bundle p q).FullyFaithful where
  preimage f := fun i => (atIndex p q i).map f
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The inverse on arrows of `bundle` preserves the local structure map
at each overlap, including noninvertible maps. -/
theorem bundle_preimage_app {X Y : ∀ i, Data (p i) (q i)}
    (f : (bundle p q).obj X ⟶ (bundle p q).obj Y) (i : I) :
    ((fullyFaithfulBundle p q).preimage f i).app = f.app i := rfl

/-- The overlap step in Theorem 10.6 works before either descent test. -/
theorem bundle_isEquivalence : (bundle p q).IsEquivalence where
  faithful := (fullyFaithfulBundle p q).faithful
  full := (fullyFaithfulBundle p q).full
  essSurj := (bundle p q).essSurj_of_surj fun X =>
    ⟨fun i => (atIndex p q i).obj X, rfl⟩

variable (P : ∀ i, ObjectProperty (Data (p i) (q i)))

/-- The chart equations of Definition 10.4 restrict objects only, so
each component square still defines a map of the tested objects. -/
def fullyFaithfulChecked : (checked p q P).FullyFaithful where
  preimage f := fun i => ObjectProperty.homMk ((atIndex p q i).map f.hom)
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- Recover the chart maps used for naturality in Theorem 10.6. -/
theorem checked_preimage_app {X Y : ∀ i, (P i).FullSubcategory}
    (f : (checked p q P).obj X ⟶ (checked p q P).obj Y) (i : I) :
    ((fullyFaithfulChecked p q P).preimage f i).hom.app = f.hom.app i := rfl

/-- Regroup the chart categories in Theorem 10.6 with all the
single-direction equations imposed at each index. -/
theorem checked_isEquivalence : (checked p q P).IsEquivalence where
  faithful := (fullyFaithfulChecked p q P).faithful
  full := (fullyFaithfulChecked p q P).full
  essSurj := (checked p q P).essSurj_of_surj fun X =>
    ⟨fun i => ⟨(atIndex p q i).obj X.obj, X.property i⟩, rfl⟩

end SHIGURE.Transition.Family
