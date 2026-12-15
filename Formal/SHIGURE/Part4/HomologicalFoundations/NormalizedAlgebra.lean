import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialResolution
import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel
import Mathlib.Algebra.Category.CommAlgCat.Monoidal

/-!
# Tensoring the polynomial resolution as algebras (C.3)

Every face and degeneracy is a unital algebra homomorphism. Forgetting
to modules identifies its action with the map used to compute Tor.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory AlgebraicTopology Simplicial DerivedTensor
universe u
variable {k : Type u} [CommRing k] (A B : CommAlgCat.{u} k)

/-- The simplicial algebra computing the derived intersection. -/
abbrev intersection : SimplicialObject (CommAlgCat.{u} k) :=
  polynomial A ⋙ MonoidalCategory.tensorRight B

/-- Normalization of the underlying modules of the intersection algebra. -/
abbrev intersectionComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  (normalizedMooreComplex _).obj (intersection A B ⋙ underlying k)

/-- Tensoring before forgetting produces the same simplicial module. -/
theorem intersection_underlying :
    intersection A B ⋙ underlying k = (modules A).left ⋙ tensor (ModuleCat.of k B) := by
  apply CategoryTheory.Functor.ext
  · intro X Y f
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · intro X
    rfl

end SHIGURE.PolynomialResolution
