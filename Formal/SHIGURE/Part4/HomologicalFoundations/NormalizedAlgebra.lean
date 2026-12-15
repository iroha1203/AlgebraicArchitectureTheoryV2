import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialResolution
import Formal.SHIGURE.Part4.HomologicalFoundations.TorModel
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensoring the polynomial resolution as algebras (C.3)

Every face and degeneracy is a unital algebra homomorphism. Forgetting
to modules identifies its action with the map used to compute Tor.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory AlgebraicTopology Simplicial DerivedTensor
open scoped TensorProduct
universe u
variable {k : Type u} [CommRing k] (A B : CommAlgCat.{u} k)

/-- Tensoring with B over k on commutative k-algebras. -/
def tensorAlgebra (B : CommAlgCat.{u} k) : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj R := CommAlgCat.of k (R ⊗[k] B)
  map f := CommAlgCat.ofHom (Algebra.TensorProduct.map f.hom (AlgHom.id k B))
  map_id _ := CommAlgCat.hom_ext Algebra.TensorProduct.map_id
  map_comp f g := by
    apply CommAlgCat.hom_ext
    simp only [CommAlgCat.hom_ofHom, CommAlgCat.hom_comp]
    exact Algebra.TensorProduct.ext (AlgHom.ext fun _ => rfl) (AlgHom.ext fun _ => rfl)

/-- The simplicial algebra computing the derived intersection. -/
abbrev intersection : SimplicialObject (CommAlgCat.{u} k) :=
  polynomial A ⋙ tensorAlgebra B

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
