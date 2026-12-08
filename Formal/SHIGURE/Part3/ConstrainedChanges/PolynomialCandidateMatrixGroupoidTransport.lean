import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid

/-! # Transport whole native groupoid operations to their independent Hom data

## Implementation notes

The source Hom is the separately specified matrix data. The full native
Hom bijections determine the category operations on this same source data.
-/

universe v w w'

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

/-- Use the native groupoid operations through actual Hom bijections.
The matrices remain the stored morphisms. -/
def matrixGroupoid {A : Type v} [Groupoid.{w} A] (H : A → A → Type w')
    (e : ∀ a b, H a b ≃ (a ⟶ b)) : Groupoid.{w'} A where
  Hom := H
  id a := (e a a).symm (𝟙 a)
  comp {a b c} f g := (e a c).symm (e a b f ≫ e b c g)
  id_comp f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Category.id_comp]
  comp_id f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Category.comp_id]
  assoc f g h := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Category.assoc]
  inv {a b} f := (e b a).symm (Groupoid.inv (e a b f))
  inv_comp f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Groupoid.inv_comp]
  comp_inv f := by
    apply (e _ _).injective
    simp only [Equiv.apply_symm_apply, Groupoid.comp_inv]

/-- Evaluate each independently stored morphism through its original native Hom bijection. -/
def matrixEvaluation {A : Type v} [G : Groupoid.{w} A] (H : A → A → Type w')
    (e : ∀ a b, H a b ≃ (a ⟶ b)) : @CategoryTheory.Functor A (matrixGroupoid H e).toCategory A G.toCategory := by
  letI : Category.{w'} A := (matrixGroupoid H e).toCategory
  exact
    { obj := id
      map := fun {a b} f => e a b f
      map_id a := (e a a).apply_symm_apply _
      map_comp f g := (e _ _).apply_symm_apply _ }

/-- The original native Hom reader is a two-sided inverse to evaluation on every morphism. -/
def matrixEvaluationFullyFaithful {A : Type v} [G : Groupoid.{w} A] (H : A → A → Type w')
    (e : ∀ a b, H a b ≃ (a ⟶ b)) :
    @CategoryTheory.Functor.FullyFaithful A (matrixGroupoid H e).toCategory A G.toCategory
      (matrixEvaluation H e) := by
  letI : Category.{w'} A := (matrixGroupoid H e).toCategory
  exact
    { preimage := fun {a b} f => (e a b).symm f
      map_preimage := fun {a b} f => (e a b).apply_symm_apply f
      preimage_map := fun {a b} f => (e a b).symm_apply_apply f }

/-- The literal morphism data and their evaluation give equivalent groupoids on the same chart objects. -/
def matrixEvaluationEquivalence {A : Type v} [G : Groupoid.{w} A] (H : A → A → Type w')
    (e : ∀ a b, H a b ≃ (a ⟶ b)) :
    @CategoryTheory.Equivalence A A (matrixGroupoid H e).toCategory G.toCategory := by
  letI : Category.{w'} A := (matrixGroupoid H e).toCategory
  let full := matrixEvaluationFullyFaithful H e
  letI : (matrixEvaluation H e).IsEquivalence :=
    { faithful := full.faithful
      full := full.full
      essSurj := ⟨fun a => ⟨a, ⟨@CategoryTheory.Iso.refl A G.toCategory a⟩⟩⟩ }
  exact (matrixEvaluation H e).asEquivalence

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
