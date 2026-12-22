import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveSpectrumTests
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialGraphs

/-! # Equivalence of algebra-test and scheme-test graph tables over Spec R

## Implementation notes

On a scheme test use its ring of global functions and the canonical
tensor identification. Conversely, on an algebra test restrict the graph
to its spectrum. The inverse calculations use the two relative adjunction
formulas proved for the actual test points. In particular a value on a
nonaffine test is forced by the value on the spectrum of its functions.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {M N P : ModuleCat.{u} R}
  [Module.Finite R M] [Module.Projective R M]
  [Module.Finite R N] [Module.Projective R N]

/-- A natural graph on scalar extensions gives the operation at every test scheme. -/
def toSheaf (G : Graph M N) : SheafPolynomial.Graph (sheaf M) (sheaf N) :=
  SheafPolynomial.Graph.read
    { app := fun _ g x => pointEquiv g N (G.app (testAlgebra g) ((pointEquiv g M).symm x))
      naturality := by
        intro X Y g f x
        obtain ⟨z, rfl⟩ := (pointEquiv g M).surjective x
        rw [Equiv.symm_apply_apply, pointEquiv_pullback, pointEquiv_pullback,
          Equiv.symm_apply_apply, G.natural] }

/-- This construction acts on points by direct evaluation of the given algebra table. -/
theorem toSheaf_app (G : Graph M N) {X : Scheme.{u}} (g : X ⟶ Spec (.of R))
    (x : testAlgebra g ⊗[R] M) :
    (toSheaf G).app X g (pointEquiv g M x) = pointEquiv g N (G.app (testAlgebra g) x) := by
  simp only [toSheaf, SheafPolynomial.Graph.app_read, Equiv.symm_apply_apply]

/-- Read the value of a scheme graph on the actual spectrum of an algebra. -/
private def tensorReading (G : SheafPolynomial.Graph (sheaf M) (sheaf N))
    (A : CommAlgCat.{u} R) (x : A ⊗[R] M) : A ⊗[R] N :=
  (spectrumPoints N A).symm (G.app _ (affine R A) (spectrumPoints M A x))

/-- Spectrum functoriality carries each reading to the one at the extended tensor. -/
private theorem tensorReading_natural (G : SheafPolynomial.Graph (sheaf M) (sheaf N))
    {A B : CommAlgCat.{u} R} (f : A →ₐ[R] B) (x : A ⊗[R] M) :
    push N f (tensorReading G A x) = tensorReading G B (push M f x) := by
  apply (spectrumPoints N B).injective
  rw [tensorReading, tensorReading, ← spectrumPoints_natural, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, ← spectrumPoints_natural]
  exact G.natural.naturality_over (affineMap f) _

/-- A scheme graph supplies the original finite tables over all coefficient algebras. -/
def toTensor (G : SheafPolynomial.Graph (sheaf M) (sheaf N)) : Graph M N :=
  Graph.ofValues (tensorReading G) (tensorReading_natural G)

/-- Restriction evaluated at one tensor recovers the original scheme value exactly. -/
theorem toTensor_app (G : SheafPolynomial.Graph (sheaf M) (sheaf N))
    (S : Type u) [CommRing S] [Algebra R S] (x : S ⊗[R] M) :
    spectrumPoints N S ((toTensor G).app S x) =
      G.app _ (affine R S) (spectrumPoints M S x) := by
  change spectrumPoints N S ((toTensor G).app (CommAlgCat.of R S) x) = _
  rw [toTensor, Graph.app_ofValues _ (tensorReading_natural G), tensorReading]
  exact (spectrumPoints N S).apply_symm_apply _

/-- Simp cancels the scheme round trip and leaves all coefficient tests and finite tables. -/
@[simp] theorem toTensor_toSheaf (G : Graph M N) : toTensor (toSheaf G) = G := by
  apply Graph.ext
  intro A x
  apply (spectrumPoints N A).injective
  rw [toTensor_app, spectrumPoints_apply, spectrumPoints_apply, toSheaf_app, G.natural]

/-- Simp cancels the algebra round trip and leaves the graph at all points of every test. -/
@[simp] theorem toSheaf_toTensor (G : SheafPolynomial.Graph (sheaf M) (sheaf N)) :
    toSheaf (toTensor G) = G := by
  apply SheafPolynomial.Graph.ext
  intro X g x
  obtain ⟨z, rfl⟩ := (pointEquiv g M).surjective x
  rw [toSheaf_app, ← spectrumPoints_global g, toTensor_app]
  have e := G.natural.naturality_over (globalPoint g) (spectrumPoints M (testAlgebra g) z)
  rw [spectrumPoints_global] at e
  exact e

/-- Theorem 22.2a(3). The two descriptions of the independent graph data
are equivalent for finite projective modules, with no bases in the data. -/
def graphEquiv (M N : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N] :
    Graph M N ≃ SheafPolynomial.Graph (sheaf M) (sheaf N) :=
  ⟨toSheaf, toTensor, toTensor_toSheaf, toSheaf_toTensor⟩

/-- All algebra-test graphs of linear comparisons agree with the associated sheaf maps. -/
theorem toSheaf_linear (k : M ⟶ N) :
    toSheaf (LinearGraph.read k).graph =
      SheafPolynomial.Graph.read (SheafNaturalMap.ofModuleHom ((tilde.functor (.of R)).map k)) := by
  apply SheafPolynomial.Graph.ext
  intro X g x
  obtain ⟨z, rfl⟩ := (pointEquiv g M).surjective x
  rw [toSheaf_app, LinearGraph.read_app, SheafPolynomial.Graph.app_read,
    SheafNaturalMap.ofModuleHom_app]
  exact (pointEquiv_map g k z).symm

/-- Relational composition is unchanged when all tests are transferred to the scheme side. -/
theorem toSheaf_comp [Module.Finite R P] [Module.Projective R P] (G : Graph M N) (K : Graph N P) :
    toSheaf (G.comp K) = (toSheaf G).comp (toSheaf K) := by
  apply SheafPolynomial.Graph.ext
  intro X g x
  obtain ⟨z, rfl⟩ := (pointEquiv g M).surjective x
  have e : ∀ y, ((toSheaf G).comp (toSheaf K)).app X g y =
      (toSheaf K).app X g ((toSheaf G).app X g y) :=
    fun y => MapTable.apply_comp (toSheaf G).table (toSheaf K).table ⟨X, g⟩ y
  rw [e, toSheaf_app, toSheaf_app, toSheaf_app, Graph.comp_app]

end

end SHIGURE.Reconstruction.ProjectiveTests
