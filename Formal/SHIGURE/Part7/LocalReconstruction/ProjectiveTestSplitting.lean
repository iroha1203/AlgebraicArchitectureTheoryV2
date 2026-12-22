import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestUnit
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Global sections on arbitrary tests for a finite projective carrier

## Implementation notes

A chosen finite free surjection has a section by projectivity. The resulting
decomposition of the identity works both on tensor products and on sections.
Thus injectivity and surjectivity of the canonical extension map reduce to
the coefficient line. No decomposition is stored in the comparison, and the
test scheme is arbitrary.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {X : Scheme.{u}}

/-- A finite family of coefficient functionals and elements recovers the identity map. -/
theorem exists_decomposition (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (p : Fin n → (M ⟶ line R)) (i : Fin n → (line R ⟶ M)),
      ∑ j, p j ≫ i j = 𝟙 M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨n, fun j => ModuleCat.ofHom (X := M) (Y := R)
      ((LinearMap.proj (R := R) (φ := fun _ : Fin n => R) j).comp g),
    fun j => ModuleCat.ofHom (X := R) (Y := M)
      (f.comp (LinearMap.single R (fun _ : Fin n => R) j)), ?_⟩
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_sum]
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  change ∑ j : Fin n, f (Pi.single j (g x j)) = x
  rw [← map_sum, Finset.univ_sum_single]
  exact DFunLike.congr_fun hg x

section Decomposition

variable {n : ℕ} (p : Fin n → (M ⟶ line R)) (i : Fin n → (line R ⟶ M))
  (h : ∑ j, p j ≫ i j = 𝟙 M)

include h in
/-- The decomposition is an identity after extension along every coefficient map. -/
theorem tensor_decomposition {S : Type u} [CommRing S] [Algebra R S] (x : S ⊗[R] M) :
    ∑ j, (i j).hom.baseChange S ((p j).hom.baseChange S x) = x := by
  have e := congrArg (LinearMap.baseChangeHom R S M M) (congrArg ModuleCat.Hom.hom h)
  rw [ModuleCat.hom_sum, ModuleCat.hom_id, map_sum] at e
  have a := DFunLike.congr_fun e x
  simpa only [LinearMap.sum_apply, LinearMap.baseChangeHom_apply, ModuleCat.hom_comp,
    LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.baseChange_id,
    LinearMap.id_apply] using a

include h in
/-- The same identity holds for sections on every test, including nonaffine tests. -/
theorem sections_decomposition (g : X ⟶ Spec (.of R)) (x : Sections g M) :
    ∑ j, sectionAction g (i j) (sectionAction g (p j) x) = x := by
  have e := congrArg (sectionActionAdd g x M) h
  rw [map_sum] at e
  change ∑ j, sectionAction g (p j ≫ i j) x = sectionAction g (𝟙 M) x at e
  simpa only [sectionAction_comp, sectionAction_id] using e

end Decomposition

/-- Theorem 22.2a(3). The original tensor-to-section comparison is bijective
on every test for every finite projective module over the affine base. -/
theorem sectionMap_bijective (g : X ⟶ Spec (.of R)) (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] : Function.Bijective (sectionMap g M) := by
  obtain ⟨n, p, i, h⟩ := exists_decomposition M
  constructor
  · intro x y e
    have same (j : Fin n) :
        (p j).hom.baseChange (testAlgebra g) x = (p j).hom.baseChange (testAlgebra g) y := by
      apply (line_bijective g).1
      rw [← sectionMap_map, ← sectionMap_map, e]
    exact (tensor_decomposition p i h x).symm.trans
      ((Finset.sum_congr rfl fun j _ => congrArg ((i j).hom.baseChange (testAlgebra g))
        (same j)).trans (tensor_decomposition p i h y))
  · intro y
    choose z hz using fun j => (line_bijective g).2 (sectionAction g (p j) y)
    refine ⟨∑ j, (i j).hom.baseChange (testAlgebra g) (z j), ?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (sections_decomposition p i h g y)
    exact Finset.sum_congr rfl fun j _ =>
      (sectionMap_map g (i j) (z j)).symm.trans (congrArg (sectionAction g (i j)) (hz j))

/-- The canonical section comparison is linear over the entire algebra of test functions. -/
def sectionEquiv (g : X ⟶ Spec (.of R)) (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] :
    testAlgebra g ⊗[R] M ≃ₗ[testAlgebra g] Sections g M :=
  LinearEquiv.ofBijective (sectionMap g M) (sectionMap_bijective g M)

/-- Genuine module-valued scheme points are precisely the points of the scalar extension. -/
def pointEquiv (g : X ⟶ Spec (.of R)) (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M] :
    testAlgebra g ⊗[R] M ≃ ModulePoint (sheaf M) g :=
  (sectionEquiv g M).toEquiv.trans (modulePointTopEquiv (sheaf M) g).symm

/-- Read a comparison point on the top open, recovering the canonical tensor map. -/
theorem pointEquiv_top (g : X ⟶ Spec (.of R)) [Module.Finite R M] [Module.Projective R M]
    (x : testAlgebra g ⊗[R] M) :
    modulePointTopEquiv (sheaf M) g (pointEquiv g M x) = sectionMap g M x :=
  (modulePointTopEquiv (sheaf M) g).apply_symm_apply _

end

end SHIGURE.Reconstruction.ProjectiveTests
