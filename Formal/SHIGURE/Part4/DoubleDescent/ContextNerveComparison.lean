import Formal.SHIGURE.Part4.DoubleDescent.ContextNerveEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.InclusionRead

/-! # One-direction comparison for the context axis of Theorem 10.6

## Implementation notes

Composing the comparison with the change of presentation retains
the actual components and the composition comparisons supplied by
the presheaf. This gives both the chart and the overlap functors
used when the context axis is processed first.
-/

noncomputable section
namespace SHIGURE.Inclusion.Nerve
open CategoryTheory Opposite
universe u v w t
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) (m : Meets C)
  {I : Type t} (U : I → C)
variable {U} {X : C} (h : ∀ i, U i ≤ X)

/-- The one-direction comparison to checked transitions. -/
def compare : Fiber F X ⥤ (valid F m U).FullSubcategory :=
  Inclusion.comparison F h ⋙ encode F m U

/-- Each chart is obtained by the original restriction. -/
theorem compare_obj (A : Fiber F X) (i : I) :
    ((compare F m h).obj A).obj.obj i = (res F (h i)).obj A := rfl

/-- The transition is the specified comparison of the two successive restrictions. -/
theorem compare_edge (A : Fiber F X) (i j : I) :
    edge ((compare F m h).obj A).obj i j =
      eqToIso ((successive F (h j) (m.right (U i) (U j)) A).trans
        (successive F (h i) (m.left (U i) (U j)) A).symm) := rfl

/-- Each entry of the comparison map is the same restricted structure map. -/
theorem compare_map {A B : Fiber F X} (f : A ⟶ B) (i : I) :
    ((compare F m h).map f).hom.app i = (res F (h i)).map f := rfl

/-- A single descent equivalence supplies the comparison on the chart category. -/
theorem compare_isEquivalence [(Inclusion.comparison F h).IsEquivalence] :
    (compare F m h).IsEquivalence := by
  letI := encode_isEquivalence F m U
  change (Inclusion.comparison F h ⋙ encode F m U).IsEquivalence
  infer_instance

/-- The overlap comparison can forget the equations and still recover all arrows. -/
theorem compare_fullyFaithful [(Inclusion.comparison F h).IsEquivalence] :
    (compare F m h ⋙ (valid F m U).ι).Full ∧
    (compare F m h ⋙ (valid F m U).ι).Faithful := by
  letI := compare_isEquivalence F m h
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.Inclusion.Nerve
