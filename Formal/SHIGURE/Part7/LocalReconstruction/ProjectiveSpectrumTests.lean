import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveTestNaturality

/-! # The original algebra test and the spectrum of its functions

## Implementation notes

Appendix B.2 gives the relative map to the spectrum of global sections.
For an affine test the section expansion is bijective. For an arbitrary
test the relative map induces a left inverse of this expansion. These
formulas, applied to the tensor comparison, recover the test points in
both directions without an affineness assumption on the general test.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] {X : Scheme.{u}}

/-- The original affine test over the coefficient spectrum. -/
abbrev affine (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Spec (.of S) ⟶ Spec (.of R) :=
  (specOver (k := R) S).hom

/-- The actual morphism of affine test schemes induced by an algebra map. -/
abbrev affineMap (f : S →ₐ[R] T) : Over.mk (affine R T) ⟶ Over.mk (affine R S) :=
  specOverMap f

/-- The algebra-to-functions map obtained by applying Appendix B.2 to the identity test. -/
def spectrumMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    S →ₐ[R] testAlgebra (affine R S) :=
  specOverPointEquiv (specOver (k := R) S) S (𝟙 _)

/-- The relative section expansion uses exactly the inverse global-section isomorphism. -/
theorem spectrumMap_apply (R : Type u) [CommRing R] [Algebra R S] (s : S) :
    spectrumMap R S s = (Scheme.ΓSpecIso (.of S)).inv s := by
  have hi : specGlobalHom (𝟙 (Spec (.of S))) = (Scheme.ΓSpecIso (.of S)).inv := by
    change ((ΓSpec.adjunction.homEquiv (Spec (.of S)) (op (.of S))).symm (𝟙 _)).unop = _
    rw [Adjunction.homEquiv_counit, (Scheme.Γ.rightOp).map_id (Spec (.of S)),
      Category.id_comp, ΓSpec.adjunction_counit_app]
    rfl
  exact congrArg (fun a : CommRingCat.of S ⟶ Γ(Spec (.of S), ⊤) => a s) hi

/-- The normalization of the affine test is bijective over the original ring. -/
theorem spectrumMap_bijective (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Function.Bijective (spectrumMap R S) := by
  rw [show ⇑(spectrumMap R S) = ⇑(Scheme.ΓSpecIso (.of S)).inv from
    funext (spectrumMap_apply R)]
  exact (ConcreteCategory.isIso_iff_bijective _).mp inferInstance

/-- Expansion of test scalars commutes with every algebra homomorphism. -/
theorem spectrumMap_natural (f : S →ₐ[R] T) :
    (testMap (affineMap f)).comp (spectrumMap R S) = (spectrumMap R T).comp f := by
  have e := specOverPointEquiv_precomp (specOverMap f) (𝟙 (specOver (k := R) S))
  have h := specOverPointEquiv_postcomp (specOver (k := R) T) (𝟙 _) f
  rw [Category.comp_id] at e
  rw [Category.id_comp] at h
  exact e.symm.trans h

/-- The relative map of an arbitrary scheme test to the spectrum of its functions. -/
def globalPoint (g : X ⟶ Spec (.of R)) :
    Over.mk g ⟶ Over.mk (affine R (testAlgebra g)) :=
  (specOverPointEquiv (Over.mk g) (testAlgebra g)).symm (AlgHom.id R _)

/-- Pulling back the expanded functions along the relative map returns the original functions. -/
theorem globalPoint_map (g : X ⟶ Spec (.of R)) :
    (testMap (globalPoint g)).comp (spectrumMap R (testAlgebra g)) = AlgHom.id R _ := by
  have e := specOverPointEquiv_precomp (T := specOver (k := R) (testAlgebra g))
    (globalPoint g) (𝟙 (specOver (k := R) (testAlgebra g)))
  rw [Category.comp_id] at e
  exact e.symm.trans ((specOverPointEquiv (Over.mk g) (testAlgebra g)).apply_symm_apply _)

/-- At an affine test the scalar expansion is an equivalence on tensor products. -/
def spectrumTensor (M : ModuleCat.{u} R) (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] M ≃ testAlgebra (affine R S) ⊗[R] M :=
  (TensorProduct.congr
    (LinearEquiv.ofBijective (spectrumMap R S).toLinearMap (spectrumMap_bijective R S))
    (LinearEquiv.refl R M)).toEquiv

variable {M : ModuleCat.{u} R} [Module.Finite R M] [Module.Projective R M]

/-- Identify an actual scalar extension with points over the original test spectrum. -/
def spectrumPoints (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (S : Type u) [CommRing S] [Algebra R S] :
    S ⊗[R] M ≃ ModulePoint (sheaf M) (affine R S) :=
  (spectrumTensor M S).trans (pointEquiv (affine R S) M)

/-- The tensor point over the spectrum is obtained by the actual map on functions. -/
theorem spectrumPoints_apply (x : S ⊗[R] M) :
    spectrumPoints M S x = pointEquiv (affine R S) M (push M (spectrumMap R S) x) := rfl

/-- The point comparison is natural in every test algebra over R. -/
theorem spectrumPoints_natural (f : S →ₐ[R] T) (x : S ⊗[R] M) :
    modulePointPullbackOver (affineMap f) (sheaf M) (spectrumPoints M S x) =
      spectrumPoints M T (push M f x) := by
  rw [spectrumPoints_apply, spectrumPoints_apply, pointEquiv_over, ← push_comp,
    spectrumMap_natural, push_comp]

/-- Every point over an arbitrary scheme is the pullback of the point on the
spectrum of its global sections corresponding to the same tensor. -/
theorem spectrumPoints_global (g : X ⟶ Spec (.of R)) (x : testAlgebra g ⊗[R] M) :
    modulePointPullbackOver (globalPoint g) (sheaf M) (spectrumPoints M (testAlgebra g) x) =
      pointEquiv g M x := by
  rw [spectrumPoints_apply, pointEquiv_over, ← push_comp, globalPoint_map, push_id]

end

end SHIGURE.Reconstruction.ProjectiveTests
