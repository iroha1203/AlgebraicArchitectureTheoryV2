import Formal.SHIGURE.Part7.LocalReconstruction.RelativeInvariantNames
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeEvaluations
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Types.Basic

/-! # Testing name changes, evaluation and fixed identifications in §22.3

The two isomorphic labels can be interchanged as mathematical objects.
The primitive test can still distinguish them, either on objects or on
comparisons. These are independent checks on a proposed change of names.

## Implementation notes

Test the change of names in Setting 22.4 on a codiscrete category, where a comparison
exists between any two labels. A discrete test alone could not distinguish forgetting
a name from preserving its chosen round-trip comparison.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.PredicateExamples

open CategoryTheory

/-- The opposite arrow is inverse because all four Hom sets are singletons. -/
local instance (X : Type) : IsGroupoid (Codiscrete X) where
  all_isIso _ := ⟨⟨(), rfl, rfl⟩⟩

/-- Forget the Boolean label and choose a particular representative on return. -/
def chooseName (b : Bool) : Codiscrete Bool ≌ Codiscrete Unit :=
  CategoryTheory.Equivalence.mk (Codiscrete.functor fun _ => ())
    (Codiscrete.functor fun _ => b) Codiscrete.natIso Codiscrete.natIso

/-- The input has two isomorphic records, only one of which is permitted. -/
def selected : Criteria (Codiscrete Bool) where
  objects := Tables.read fun x => x.as = true
  arrows _ _ := Tables.read fun _ => True
  refl _ := trivial
  trans _ _ _ _ _ _ _ := trivial
  symm _ _ _ _ := trivial

/-- Both records may occur, but their two labels cannot be compared. -/
def sameLabel : Criteria (Codiscrete Bool) where
  objects := Tables.read fun _ => True
  arrows x y := Tables.read fun _ => x.as = y.as
  refl _ := rfl
  trans _ _ _ _ _ h k := Eq.trans h k
  symm _ _ _ h := Eq.symm h

/-- Both labels are now valid and comparable in either direction. -/
def comparable : Criteria (Codiscrete Bool) where
  objects := Tables.read fun _ => True
  arrows _ _ := Tables.read fun _ => True
  refl _ := trivial
  trans _ _ _ _ _ _ _ := trivial
  symm _ _ _ _ := trivial

/-- A pair of accepted records requires both directions of any permitted comparison.
One directed arrow alone cannot form the comparison groupoid of Setting 22.4. -/
theorem inverse_test :
    ((comparable.arrows ⟨false⟩ ⟨true⟩).value () ∧
      (comparable.arrows ⟨true⟩ ⟨false⟩).value ()) ∧
      ¬ ∃ t : Criteria (Codiscrete Bool),
        t.objects.value ⟨false⟩ ∧ t.objects.value ⟨true⟩ ∧
        (t.arrows ⟨false⟩ ⟨true⟩).value () ∧ ¬ (t.arrows ⟨true⟩ ⟨false⟩).value () := by
  refine ⟨⟨trivial,trivial⟩, ?_⟩
  rintro ⟨t, x, y, p, q⟩
  have e := t.symm x y () p
  have i : inv (show (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩ from ()) = () :=
    Subsingleton.elim (α := Unit) _ _
  rw [i] at e
  exact q e

/-- A choice of representative can lose object admissibility. -/
theorem object_test :
    selected.Renaming (chooseName true) ∧ ¬ selected.Renaming (chooseName false) :=
  ⟨fun _ _ => ⟨rfl, trivial⟩, fun h => Bool.false_ne_true (h ⟨true⟩ rfl).1⟩

/-- Even when all objects are permitted, the round-trip comparison is a separate test. -/
theorem comparison_test :
    sameLabel.Renaming CategoryTheory.Equivalence.refl ∧
      ¬ sameLabel.Renaming (chooseName true) :=
  ⟨fun _ _ => ⟨trivial, rfl⟩, fun h => Bool.false_ne_true (h ⟨false⟩ trivial).2⟩

/-- The one-sided test is satisfied and still changes the answer on a rejected
name. The same comparison witnesses failure of the stronger hypothesis. -/
theorem rejected_name :
    selected.Renaming (chooseName true) ∧
    ¬ selected.objects.value ⟨false⟩ ∧
    (selected.read (chooseName true)).objects.value
      ((chooseName true).functor.obj ⟨false⟩) ∧
    ¬ ∀ {x y : Codiscrete Bool}, (x ⟶ y) →
      (selected.objects.value x ↔ selected.objects.value y) := by
  refine ⟨object_test.1, Bool.false_ne_true, rfl, ?_⟩
  intro h
  exact Bool.false_ne_true ((h (show (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩ from ())).mpr rfl)

/-- On the same change of names the comparison-invariant predicate succeeds. -/
theorem invariant_names (x : Codiscrete Bool) :
    comparable.objects.value x ↔
      (comparable.read (chooseName true)).objects.value ((chooseName true).functor.obj x) :=
  comparable.invariant_iff _ (fun _ => Iff.rfl) x

/-- The evaluation of a marked Boolean is its actual value. -/
def values : EvaluationTables (Discrete Bool) Bool :=
  EvaluationTables.read (𝟭 _) (𝟭 _) {true}

/-- The identity evaluation is available on a discrete input, but would distinguish
isomorphic names if used on the codiscrete category. -/
theorem evaluation_test :
    (∀ b, values.graph.graph () ⟨b⟩ b) ∧
      ¬ ∃ t : EvaluationTables (Codiscrete Bool) Bool, ∀ b, t.graph.graph () ⟨b⟩ b := by
  refine ⟨fun _ => rfl, ?_⟩
  rintro ⟨t,h⟩
  have v (b : Bool) : t.graph.apply () ⟨b⟩ = b := (t.graph.graph_iff _ _ _).mp (h b)
  have e := t.invariant (show (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩ from ())
  exact Bool.false_ne_true ((v false).symm.trans (e.trans (v true)))

/-- The prescribed membership table distinguishes the two values. -/
theorem allowed_test : true ∈ values.allowed ∧ false ∉ values.allowed :=
  ⟨rfl, Bool.false_ne_true⟩

/-- Transport of the allowed value succeeds for the identity and fails for exchange. -/
theorem promotion_test : values.promotes values id ∧ ¬ values.promotes values Bool.not :=
  ⟨fun _ h => h, fun h => Bool.false_ne_true (h true rfl)⟩

/-- The two directions of a fixed identification must be inverse on each element. -/
theorem identification_test :
    (∃ p : Changes.Identification Bool Bool, p.val.1 = 𝟙 Bool) ∧
      ¬ ∃ p : Changes.Identification Bool Bool, p.val.1 = asHom (fun _ => false) := by
  refine ⟨⟨Changes.identification _ _ (Iso.refl Bool), rfl⟩, ?_⟩
  rintro ⟨p, e⟩
  have h := p.property.1
  rw [e] at h
  exact Bool.false_ne_true ((congrArg (fun f : Bool ⟶ Bool => f false) h).symm.trans
    (congrArg (fun f : Bool ⟶ Bool => f true) h))

end SHIGURE.Reconstruction.Relative.PredicateExamples
