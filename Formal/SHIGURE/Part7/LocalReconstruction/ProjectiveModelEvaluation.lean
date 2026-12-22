import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModelMaps

/-! # Part 1 model evaluation of the affine reconstruction

## Implementation notes

The carrier tables use relational composition before extension. At each
original algebra the comparison acts by the actual scalar extension of
the recovered linear map. Evaluating the assembled sheaf model on the
spectrum gives a naturally isomorphic functor. The comparison recovers
the value of every term of every finite typed context.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests.ModelTable

open AlgebraicGeometry CategoryTheory PolynomialRealizations ModuleGraphs

noncomputable section

variable {R : Type u} [CommRing R] {T : Theory.{u}} [IsEmpty T.signature.Rel]
  [IsEmpty T.signature.Partial] {A B C : ModelTable R T}

/-- Every sort of the local identity retains the original identity graph. -/
theorem id_maps (A : ModelTable R T) : Hom.maps (𝟙 A) = fun _ => 𝟙 _ := by
  apply (Components.equiv A A).injective
  change (Hom.assemble (Hom.identity A)).onSort = _
  rw [Hom.assemble_identity]
  funext s
  change 𝟙 _ = (tilde.functor (.of R)).map ((Local.assembly R).map (𝟙 (A.data.modules s)))
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

/-- Composition on the linear graph tables is sectionwise composition before scalar extension. -/
theorem comp_maps (H : A ⟶ B) (K : B ⟶ C) :
    Hom.maps (H ≫ K) = fun t => Hom.maps H t ≫ Hom.maps K t := by
  apply (Components.equiv A C).injective
  change (Hom.assemble (Hom.comp H K)).onSort = _
  rw [Hom.assemble_comp]
  funext s
  change _ = (tilde.functor (.of R)).map
    ((Local.assembly R).map (Hom.maps H s ≫ Hom.maps K s))
  rw [Functor.map_comp, Functor.map_comp]
  rfl

/-- Formula (22.1) on the actual affine carrier tables, including arbitrary linear maps. -/
theorem comp_graph (H : A ⟶ B) (K : B ⟶ C) (s)
    (x : (A.data.modules s).carrier) (z : (C.data.modules s).carrier) :
    (Hom.maps (H ≫ K) s).val.graph () x z ↔
      ∃ y, (Hom.maps H s).val.graph () x y ∧ (Hom.maps K s).val.graph () y z := by
  rw [comp_maps]
  exact Local.comp_graph _ _ _ _

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The original primitive-preserving map over the given scalar algebra. -/
def testHom (H : A ⟶ B) : A.evaluate S ⟶ B.evaluate S :=
  ObjectProperty.homMk
    { onSort := (Hom.maps H).app S
      total_comm := fun f => Hom.total_comm H f (CommAlgCat.of R S)
      quantity_comm := fun q => Hom.quantity_comm H q (CommAlgCat.of R S)
      relation_mem := fun r => isEmptyElim r
      partial_mem := fun p => isEmptyElim p
      partial_comm := fun p => isEmptyElim p }

/-- Scalar extension on every actual test module, before changing coordinates to sections. -/
theorem testHom_apply (H : A ⟶ B) (s) (x) :
    (testHom S H).hom.onSort s x = ((Hom.maps H).linear s).hom.baseChange S x := rfl

/-- This comparison is natural for every original arrow in the affine table category. -/
theorem spectrumIso_natural (H : A ⟶ B) :
    testHom S H ≫ (B.spectrumIso S).hom =
      (A.spectrumIso S).hom ≫ (Hom.assemble H).toNativeModelHom _ (affine R S) := by
  apply Model.hom_ext
  intro s x
  exact (spectrumPoints_map ((Hom.maps H).linear s) x).symm

/-- Direct evaluation on the original algebra is a functor on every affine model and arrow. -/
def testFunctor (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    ModelTable R T ⥤ Model T where
  obj A := A.evaluate S
  map H := testHom S H
  map_id A := by
    apply Model.hom_ext
    intro s x
    rw [testHom_apply, id_maps, Model.id_apply]
    change ((Local.assembly R).map (𝟙 (A.data.modules s))).hom.baseChange S x = _
    rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.baseChange_id, LinearMap.id_apply]
  map_comp H K := by
    apply Model.hom_ext
    intro s x
    rw [testHom_apply, comp_maps, Model.comp_apply, testHom_apply, testHom_apply]
    change ((Local.assembly R).map (Hom.maps H s ≫ Hom.maps K s)).hom.baseChange S x = _
    rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.baseChange_comp]
    rfl

/-- The assembly and direct-test evaluations agree by the actual isomorphisms on tensors. -/
def testFunctorIso (T : Theory.{u}) [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    testFunctor (R := R) S T ≅ assembly R T ⋙ LocallyFreePolynomialModels.evaluate _ (affine R S) :=
  NatIso.ofComponents (fun A => A.spectrumIso S) (fun H => spectrumIso_natural S H)

/-- Theorem 22.2a(3). Evaluation of every term is recovered on its entire typed assignment set. -/
theorem term_value (A : ModelTable R T) {Γ : List T.signature.SortType}
    {s : T.signature.SortType} (t : Term T.signature Γ s)
    (x : Assignment (A.evaluate S).obj.carrier Γ) :
    spectrumPoints (A.data.carrier s) S (t.totalValue (A.evaluate S).obj x) =
      t.totalValue (A.assemble.str.toStructure _ (affine R S))
        (x.map fun a => spectrumPoints (A.data.carrier a) S) := by
  exact t.evaluates_unique _ _
    ((A.data.spectrumMap S).evaluates_map t x _ (t.evaluates_totalValue _ x))
    (t.evaluates_totalValue _ _)

end

end SHIGURE.Reconstruction.ProjectiveTests.ModelTable
