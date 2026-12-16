import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.DomainCoverRestriction

/-! # Descent of all linear maps of tensor domains in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.DomainCover
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies TensorDomains
universe u v
variable {X : Scheme.{u}} {sig : Signature.{u}} (U : FppfCover.{u,v} X)

/-- Present an original piece as a model with its specified domains. -/
def piece (D : Data sig U) (i : U.I₀) : TensorDomains.Model (U.X i) sig :=
  ⟨D.obj.obj i, D.property i⟩

/-- The transition-compatible arrows have the actual original maps on each piece. -/
def evaluate (i : U.I₀) : Data sig U ⥤ TensorDomains.Model (U.X i) sig :=
  (valid sig (U.X i)).lift
    ((localValid sig U).ι ⋙ CoeffPairs.extend (TensorCover.models (expanded sig)) U.f ⋙
      descentEvaluation (TensorCover.models (expanded sig)) U.f i)
    (fun D => D.property i)

/-- This evaluation returns the original piece of the descent datum. -/
theorem evaluate_obj (i : U.I₀) (D : Data sig U) :
    (evaluate U i).obj D = piece U D i := rfl

/-- The comparison pulls back the original domain-preserving maps. -/
theorem comparison_map {A B : TensorDomains.Model X sig} (g : A ⟶ B) (i : U.I₀) :
    letI : Flat (U.f i) := (U.map_prop i).1
    (evaluate U i).map ((comparison sig U).map g) = (pull sig (U.f i)).map g := rfl

/-- The actual identification on a chart respects both the submodule and
the partially defined operation since it is an isomorphism of models. -/
def chart (D : Data sig U) (i : U.I₀) :
    letI : Flat (U.f i) := (U.map_prop i).1
    (pull sig (U.f i)).obj (global U D) ≅ piece U D i :=
  (evaluate U i).mapIso (effective U D)

variable {D E : Data sig U} (m : D ⟶ E)

/-- Conjugate by the canonical comparisons and use full faithfulness. -/
def globalMap : global U D ⟶ global U E := by
  letI := isEquivalence sig U
  exact (comparison sig U).preimage ((effective U D).hom ≫ m ≫ (effective U E).inv)

/-- The comparison of the recovered map agrees with the given family. -/
theorem globalMap_square :
    (comparison sig U).map (globalMap U m) ≫ (effective U E).hom =
      (effective U D).hom ≫ m := by
  letI := isEquivalence sig U
  unfold globalMap
  rw [CategoryTheory.Functor.map_preimage, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- On each chart the recovered map restricts to the original one. -/
theorem globalMap_app (i : U.I₀) :
    letI : Flat (U.f i) := (U.map_prop i).1
    (pull sig (U.f i)).map (globalMap U m) ≫ (chart U E i).hom =
      (chart U D i).hom ≫ (evaluate U i).map m := by
  letI : Flat (U.f i) := (U.map_prop i).1
  have h := congrArg (evaluate U i).map (globalMap_square U m)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  exact h

end SHIGURE.DomainCover
