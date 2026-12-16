import Formal.SHIGURE.Part4.DoubleDescent.DomainNerveCompare
import Formal.SHIGURE.Part4.DoubleDescent.CoeffNerveComparison

/-! # The flat coefficient comparison on the original transitions of Definition 10.4 -/

noncomputable section
namespace SHIGURE.DomainCover.Nerve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  TensorDomains
universe u v w t a b c d
variable {X : Scheme.{u}} (σ : Signature.{u}) (C : FppfCover.{u,v} X)

/-- Changing identifications keeps the coefficient equations. -/
theorem transport {A B : Raw σ C} (e : A ≅ B) (h : coherent σ C A) : coherent σ C B :=
  CoeffPairs.Nerve.transport ((underlying σ C).mapIso e) h

/-- All compatible morphisms can be recovered before forgetting any
domain or any of the original carrier maps. -/
theorem compare_fullyFaithful :
    (compare σ C ⋙ (coherent σ C).ι).Full ∧ (compare σ C ⋙ (coherent σ C).ι).Faithful := by
  letI := compare_equiv σ C
  exact ⟨inferInstance,inferInstance⟩

/-- On the expanded presentation, the comparison has exactly the original
coefficient transitions of Definition 10.2. -/
theorem underlying_compare (A : TensorDomains.Model X σ) :
    (underlying σ C).obj (((compare σ C).obj A).obj) =
      ((CoeffPairs.Nerve.compare (TensorCover.models (expanded σ)) C.f).obj A.obj).obj := rfl

/-- No replacement of the prescribed submodules occurs on a coefficient chart. -/
theorem compare_obj (A : TensorDomains.Model X σ) (i : C.I₀) :
    letI : Flat (C.f i) := (C.map_prop i).1
    ((compare σ C).obj A).obj.obj i = (pull σ (C.f i)).obj A := rfl

/-- The comparison restricts the entire morphism, including its domain components. -/
theorem compare_map {A B : TensorDomains.Model X σ} (g : A ⟶ B) (i : C.I₀) :
    letI : Flat (C.f i) := (C.map_prop i).1
    ((compare σ C).map g).hom.app i = (pull σ (C.f i)).map g := rfl

/-- The given open cover uses these same charts and projections. -/
theorem compare_zariski (O : Scheme.OpenCover.{v} X) :
    (compare σ (effectiveOpenCoverAsFppf O)).IsEquivalence :=
  compare_equiv σ _

end SHIGURE.DomainCover.Nerve
